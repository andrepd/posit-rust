use super::*;

impl<
  const N: u32,
  const ES: u32,
  Int: crate::Int,
  const RS: u32,
> Posit<N, ES, Int, RS> {
  /// Return a [normalised](Decoded::is_normalised) `Decoded` that's the result of dividing `x` by
  /// `y`, plus the sticky bit.
  ///
  /// # Safety
  ///
  /// `x` and `y` have to be [normalised](Decoded::is_normalised), or calling this function
  /// is *undefined behaviour*.
  #[inline]
  pub(crate) unsafe fn div_kernel(x: Decoded<N, ES, RS, Int>, y: Decoded<N, ES, RS, Int>) -> (Decoded<N, ES, RS, Int>, Int) {
    // Let's use ÷ to denote true mathematical division, and / denote integer division *that rounds
    // down* (i.e. towards negative infinity, not towards zero). To divide two numbers in the form
    // `frac × 2^exp`, we have:
    //
    //   (x.frac ÷ FRAC_DENOM * 2^x.exp) ÷ (y.frac ÷ FRAC_DENOM * 2^y.exp)
    //   = (x.frac ÷ y.frac) * 2^(x.exp - y.exp)
    //   = (x.frac ÷ y.frac * FRAC_DENOM) ÷ FRAC_DENOM * 2^(x.exp - y.exp)
    //
    // Since we know `FRAC_DENOM` = `2^FRAC_WIDTH`, we can re-arrange the expression one more
    // time:
    //
    //   = (x.frac ÷ y.frac * 2^FRAC_WIDTH) ÷ FRAC_DENOM * 2^(x.exp - y.exp)
    //   = ((x.frac ÷ y.frac) << FRAC_WIDTH) ÷ FRAC_DENOM * 2^(x.exp - y.exp)
    //   = ((x.frac << FRAC_WIDTH) / y.frac) ÷ FRAC_DENOM * 2^(x.exp - y.exp)
    //
    // Meaning the result has
    //
    //   frac = (x.frac << FRAC_WIDTH) / y.frac
    //    exp = x.exp - y.exp
    //
    // But this is not quite correct. This is because `(x.frac << FRAC_WIDTH) / y.frac` may
    // underflow (for instance, 1 ÷ 1.6 = 0.625, which needs to be multiplied by 2 to stay in the
    // [1, 2[ range for positive `frac`s). This means some bits would be lost at the end. To avoid
    // this, we compute the `underflow` first, then adjust the shift amount and the exponent
    // accordingly.
    //
    //   frac = (x.frac << (FRAC_WIDTH + underflow)) / y.frac
    //    exp = x.exp - y.exp - underflow
    
    // But how do we compute the underflow? Thankfully it depends only on the relative magnitudes
    // and signs of `x.frac` and `y.frac`. By `result` we mean `x.frac ÷ y.frac`:
    // 
    // - If the result is positive (++ or --):
    //   - If |x.frac| > |y.frac|: result is > 1 (and < 2), so `underflow=0`.
    //   - If |x.frac| < |y.frac|: result is < 1 (and > 0.5), so `underflow=1`.
    //   - If |x.frac| == |y.frac|: result is 1, so `underflow=0`.
    // - If the result is negative (+- or -+):
    //   - If |x.frac| > |y.frac|: result is < -1 (and ≥ -2), so `underflow=0`.
    //   - If |x.frac| < |y.frac|: result is > -1 (and < -0.5), so `underflow=1`.
    //   - If |x.frac| == |y.frac|: result is -1, so `underflow=1`.
    // 
    // There's only one exception to this: 1 / -2 = -0.5, which is an `underflow=2` (-0.5 × 2¹ = -1
    // is not a valid negative `frac`, it needs to be -0.5 × 2² = -2).
    //
    // In order to avoid explicitly computing the absolute value, we can do slightly better by
    // looking at these two values instead: `add = x.frac + y.frac`, `sub = x.frac - y.frac` (both
    // wrapping). This removes even `cmov`s from the critical path To see how, look at the
    // following table with some examples:
    // 
    // x.frac y.frac |  add (binary) |  sub (binary) | underflow
    //   +1.2   +1.6 | +2.8 = 0b1xx… | -0.4 = 0b11x… | << 1 1
    //   +1.6   +1.6 | +3.2 = 0b1xx… |  0.0 = 0b000… | << 0 0
    //   +1.7   +1.6 | +3.3 = 0b1xx… | +0.1 = 0b00x… | << 0 0
    //
    //   +1.2   -1.6 | -0.4 = 0b11x… | +2.8 = 0b1xx… | << 1 1
    //   +1.6   -1.6 |  0.0 = 0b000… | +3.2 = 0b1xx… | << 1 0+1
    //   +1.7   -1.6 | +0.1 = 0b00x… | +3.3 = 0b1xx… | << 0 0
    //
    //   -1.2   +1.6 | +0.4 = 0b00x… | -2.8 = 0b0xx… | << 1 1
    //   -1.6   +1.6 |  0.0 = 0b000… | -3.2 = 0b0xx… | << 1 1
    //   -1.7   +1.6 | -0.1 = 0b11x… | -3.3 = 0b0xx… | << 0 0
    //
    //   -1.2   -1.6 | -2.8 = 0b0xx… | +0.4 = 0b00x… | << 1 1
    //   -1.6   -1.6 | -3.2 = 0b0xx… |  0.0 = 0b000… | << 0 1-1
    //   -1.7   -1.6 | -3.3 = 0b0xx… | -0.1 = 0b11x… | << 0 0
    //
    // This table represents all the combinations of relative magnitudes, their `add` and `sub`
    // values, and the correct `underflow` value we should produce. The binary patterns for `add`
    // and `sub` are their values modulo an `Int::BITS` integer (with `x` being _unknown_ bits that
    // are not all 0s); the following diagram might help picture that:
    // 
    //        -2      -1      +0      +1
    //        +2      +3      -4      -3
    //   -- 0b10 -- 0b11 -- 0b00 -- 0b01 --
    //
    // In this table we can see there's a pattern in the binary that leads to the following simple
    // branchless formula (among many others; we might want to empirically find the best one via an
    // exhaustive search in the future):
    // 
    //   underflow = ((add < 0) | (sub == 0)) == ((sub < 0) & (add != 0))
    // 
    // There's just one row missing: the exceptional case we mentioned above
    // 
    //   +1.0   -2.0 | -1.0 = 0b110… | +3.0 = 0b110… | << 2
    // 
    // Which implies the following correction
    // 
    //   underflow += (add == 0b110… && sub == 0b110…)
    // 
    // Putting everything together:
    let underflow = {
        let add = x.frac.wrapping_add(y.frac);
        let sub = x.frac.wrapping_sub(y.frac);

        let f1 = (add < Int::ZERO) | (sub == Int::ZERO);
        let f2 = (sub < Int::ZERO) & (add != Int::ZERO);
        
        let edge_case = Int::MIN >> 1;
        
        u32::from(f1 == f2) + u32::from((add == edge_case) & (sub == edge_case))
    };

    // SAFETY: `y` is normalised, so `y.frac` cannot be 0 nor -1.
    let (frac, sticky) = unsafe { x.frac.shift_div_rem(y.frac, Decoded::<N, ES, RS, Int>::FRAC_WIDTH + underflow) };
    let exp = x.exp - y.exp - Int::of_u32(underflow);

    (Decoded{frac, exp}, sticky)
  }

  #[inline(always)]
  pub(super) fn div(self, other: Self) -> Self {
    if self == Self::NAR || other == Self::NAR || other == Self::ZERO {
      Self::NAR
    } else if self == Self::ZERO {
      Self::ZERO
    } else {
      // SAFETY: neither `self` nor `other` are 0 or NaR
      let a = unsafe { self.decode_regular() };
      let b = unsafe { other.decode_regular() };
      let (result, sticky) = unsafe { Self::div_kernel(a, b) };
      // SAFETY: `result.is_normalised()` holds
      unsafe { result.encode_regular_round(sticky) }
    }
  }
}

use core::ops::{Div, DivAssign};
super::mk_ops!{Div, DivAssign, div, div_assign}

#[cfg(test)]
mod tests {
  super::mk_tests!{/, /=}
}
