use super::*;

impl<
  const N: u32,
  const ES: u32,
  Int: crate::Int,
  const RS: u32,
> Posit<N, ES, Int, RS> {
  /// Decode a posit **which is not 0 or NaR** into its constituent `frac`tion and `exp`onent.
  ///
  /// # Safety
  ///
  /// `self` cannot be [0](Self::ZERO) or [NaR](Self::NAR), or calling this function is *undefined
  /// behaviour*.
  pub(crate) unsafe fn decode_regular(self) -> Decoded<N, ES, RS, Int> {
    // This routine is central to nearly every nontrivial algorithm, so it's critical to get right!
    // With care, we can make it as small as ~20 instructions and ~7 cycles throughput on a modern
    // x86 CPU.
    //
    // Posits are interpreted in two's complement; the naïve way to decode them would be to take
    // the absolute value, extract the regime, exponent, and fraction fields, then negate the
    // fraction based on the sign of the original number.
    //
    // However, this entails branches (or at least `cmov`s). We can be clever and avoid this, and
    // work with the original number entirely, avoiding branches and the unecessary work of
    // negating the final result!
    //
    // We also use trickery to avoid branches in the regime decoding, which is different depending
    // on whether the regime bits are a run of 000s ended by a 1, or a run of 111s ended by a 0.

    // Shift out the JUNK_BITS, if they exist
    let x = self.0 << Self::JUNK_BITS;

    // Assume **input** invariants.
    unsafe {
      use core::hint::assert_unchecked;
      assert_unchecked(x != Int::ZERO && x != Int::MIN);
      assert_unchecked(x >> Self::JUNK_BITS  == self.0);
    }

    // Shift out the sign bit and count length of the initial run of 0s or 1s. `regime_raw` will be
    // that value minus 1.
    //
    // Example:
    //   x          = 0b10001..
    //   x << 1     = 0b0001...
    //   x_xor      = 0b1001...
    //   x_xor << 1 = 0b001....
    //   regime_raw = 2
    //
    // Example:
    //   x          = 0b011110..
    //   x << 1     = 0b11110...
    //   x_xor      = 0b10001...
    //   x_xor << 1 = 0b0001....
    //   regime_raw = 3
    let x_xor = x ^ (x << 1);
    // SAFETY: `x << 1` is not 0, therefore it starts with a run of 1s terminated by a 0 or be a
    // run of 0s terminated by a 1, therefore `(x ^ (x << 1)) << 1` will start with a run of 0s
    // terminated by a 1 which is, at the rightmost, in the 2nd least significant bit.
    let regime_raw = unsafe { (x_xor << 1).leading_zeros_nonzero() };
    unsafe { core::hint::assert_unchecked(regime_raw <= Self::BITS - 2) };

    // For b-posits: the regime is capped at `RS`, so simply cap the `regime_raw` at `RS - 1`.
    // Note that due to the previous `assert_unchecked`, this is elided for normal posits, where
    // `RS == BITS`.
    let regime_raw = regime_raw.min(Self::RS - 1);

    // Now, the regime bits are supposed to encode a regime
    //
    //   n-1, if the regime bits are a run of n 1s terminated by a 0
    //   -n,  if the regime bits are a run of n 0s terminated by a 1
    //
    // But also, if the number is negative, we are supposed to take the two's complement before
    // interpreting these bits, which flips these bits (and adds one, but in all cases this one
    // will be "absorbed" by the other fields to the right of it, more on that later). But we have
    // a number that is precisely
    //
    //   0, if the regime is a run of 0s and the sign bit is 0 (positive)
    //      or the regime is a run of 1s and the sign bit is 1 (negative)
    //   1, if the regime is a run of 1s and the sign bit is 0 (positive)
    //      or the regime is a run of 0s and the sign bit is 1 (negative)
    //
    // It is the msb of `x_xor`, which is the sign bit xor the regime bit! But remember that in
    // two's complement `-n = -n + 1 - 1 = -(n - 1) - 1 = !(n - 1) + 1 - 1 = !(n - 1)`. So we can
    // work with `regime_raw` directly and have regime be
    //
    //   n-1 = regime_raw,  if the msb of x_xor is 1
    //   -n  = !regime_raw, if the msb of x_xor is 0
    //
    // If this is somewhat tricky to see that it's correct, use pen and paper to work it out
    // (or trust the tests)!
    let regime = Int::of_u32(regime_raw).not_if_positive(x_xor);

    // Shift out sign and regime bits. If the regime length is smaller than `RS` (automatically
    // true if there's no cap on the regime bits, i.e. `RS == N`), then we have:
    //
    //   1 sign bit, `regime_raw + 1` run of 0s or 1s, 1 terminating bit
    //
    // If the regime length is equal to `RS`, which can only happen if RS is smaller than N - 2
    // anyway, then the regime was terminated by hitting the cap, therefore there's no terminating
    // bit, so we have:
    //
    //   1 sign bit, `regime_raw + 1` run of 0s or 1s
    let y =
      if const { Self::RS == Self::BITS } {
        x << 3 << regime_raw
      } else {
        x << 2 << regime_raw << u32::from(regime_raw != Self::RS - 1)
      };

    // The rightmost `ES` bits of `y` are the exponent. However, we still need to negate them if
    // the Posit is negative (remember, we are supposed to interpret the fields from the two's
    // complement absolute value of its bits).
    //
    // A detail is that this is where the carry comes in TODO ELABORATE
    let exponent =
      if const { Self::ES != 0 } {
        y.not_if_negative(x).lshr(Int::BITS - Self::ES)
      } else {
        Int::ZERO
      };

    // The rest of the bits of `y` are the fraction. Here we *don't* need to do anything about the
    // two's complement absolute value, since the `frac` we want to decode is signed (with the
    // same sign as the posit, of course). We just need to shift out the leftmost ES bits from
    // `y`.
    let fraction = y << Self::ES;

    // The fraction contains "hidden bits". That is, there is always an implicit `1.0` factor in
    // the fraction, such that the `fffff` fraction bits encode a value `1.fffff`. For instance,
    // the fraction bits `0b0100…` (= 0.25) encode the value `1.25`.
    // 
    // For negative numbers, there is an implicit `-2.0` factor. For instance, this fraction bits
    // `0b0100…` (= 0.25) encode the value `-1.75` (= -2.0 + 0.25).
    // 
    // Given that in our representation of `decoded.frac` the value +1.0 is represented as
    // `0b01_000…` and the value -2.0 as `0b10_000…` (see doc-string of [Decoded] if you don't
    // understand it), we do this transformation: shift right by `Int::BITS - 1`, left by
    // `Int::BITS - 2`, xor with `0b01000…`. Observe:
    // 
    //   Positive: x = 0b0xxx… [>> (BITS - 1) << (BITS - 2)] 0b00_000… [^ 0b01000…] 0b01_000…
    //   Negative: x = 0b1xxx… [>> (BITS - 1) << (BITS - 2)] 0b11_000… [^ 0b01000…] 0b10_000…
    //
    // Super cheap as we already had to compute `x >> (Int::BITS - 1)` for an intermediate
    // calculation above.
    let hidden_bits = (x >> (Int::BITS - 1) << (Int::BITS - 2)) ^ (Int::MIN.lshr(1));

    // Finally, assemble the frac (= fraction bits + hidden bits) and exp (= regime × 2^ES +
    // exponent).
    //
    // We use `disjoint_bitor` instead of just bitwise-or, in to give the compiler a bit more
    // freedom to emit either a `|` or a `+`.
    let frac = unsafe { Int::disjoint_bitor(
      hidden_bits,
      fraction.lshr(2),
    )};
    let exp = unsafe { Int::disjoint_bitor(
      regime << Self::ES,
      exponent,
    )};

    let decoded = Decoded{frac, exp};

    // Assume **output** invariants.
    unsafe {
      use core::hint::assert_unchecked;

      assert_unchecked(decoded.is_normalised());
      assert_unchecked(x.is_positive() == frac.is_positive());
      assert_unchecked(x >> (Int::BITS - 1) == frac >> (Int::BITS - 1));

      let max_is_pow2 = Int::from(Self::FRACTION_BITS_WORST == 0);
      assert_unchecked(!x.is_positive() || Self::MIN_EXP <= exp && exp <= Self::MAX_EXP);
      assert_unchecked( x.is_positive() || Self::MIN_EXP - max_is_pow2 <= exp && exp <= Self::MAX_EXP - max_is_pow2);

      assert_unchecked(!x.is_positive() || Int::MIN.lshr(1) <= frac);
      assert_unchecked( x.is_positive() || frac <= !Int::MIN.lshr(1));
      assert_unchecked(frac & Int::ONE == Int::ZERO);
    }

    decoded
  }

  /// Decode a posit. The core logic lives in [Self::decode_regular].
  ///
  /// If the posit is an exception value ([0](Posit::ZERO) or [NaR](Posit::NAR)), return
  /// `Err(self)` instead.
  #[cfg(test)]
  pub(crate) fn try_decode(self) -> Result<Decoded<N, ES, RS, Int>, Posit<N, ES, Int, RS>> {
    if self == Self::ZERO || self == Self::NAR {
      Err(self)
    } else {
      // SAFETY: `self` is not 0 or NaR
      Ok(unsafe { self.decode_regular() })
    }
  }
}

#[cfg(test)]
mod tests {
  use super::*;

  use malachite::rational::Rational;
  use proptest::prelude::*;
  use super::test::posit_6_2;

  #[test]
  fn posit_6_2_manual() {
    for (posit, decoded) in posit_6_2() {
      assert_eq!(unsafe { posit.decode_regular() }, decoded)
    }
  }

  macro_rules! test_exhaustive {
    ($name:ident, $posit:ty) => {
      #[test]
      fn $name() {
        for p in <$posit>::cases_exhaustive() {
          assert_eq!(
            Rational::try_from(p),
            Ok(Rational::from(p.try_decode().expect("Invalid test case!"))),
          )
        }
      }
    }
  }

  macro_rules! test_proptest {
    ($name:ident, $decoded:ty) => {
      proptest!{
        #![proptest_config(ProptestConfig::with_cases(4 * crate::PROPTEST_CASES))]
        #[test]
        fn $name(p in <$decoded>::cases_proptest()) {
          assert_eq!(
            Rational::try_from(p),
            Ok(Rational::from(p.try_decode().expect("Invalid test case!"))),
          )
        }
      }
    }
  }

  // Rule of thumb: in release builds, including the conversions to rational, 1-3us per iteration,
  // or 300k-1000k checks per second.

  test_exhaustive!{posit_10_0_exhaustive, Posit::<10, 0, i16>}
  test_exhaustive!{posit_10_1_exhaustive, Posit::<10, 1, i16>}
  test_exhaustive!{posit_10_2_exhaustive, Posit::<10, 2, i16>}
  test_exhaustive!{posit_10_3_exhaustive, Posit::<10, 3, i16>}

  test_exhaustive!{posit_8_0_exhaustive, Posit::<8, 0, i8>}
  test_exhaustive!{posit_20_4_exhaustive, Posit::<20, 4, i32>}

  test_exhaustive!{p8_exhaustive, crate::p8}
  test_exhaustive!{p16_exhaustive, crate::p16}
  test_proptest!{p32_proptest, crate::p32}
  test_proptest!{p64_proptest, crate::p64}

  test_exhaustive!{posit_3_0_exhaustive, Posit::<3, 0, i8>}
  test_exhaustive!{posit_4_0_exhaustive, Posit::<4, 0, i8>}
  test_exhaustive!{posit_4_1_exhaustive, Posit::<4, 1, i8>}

  test_exhaustive!{bposit_8_3_6_exhaustive, Posit::<8, 3, i8, 6>}
  test_exhaustive!{bposit_16_5_6_exhaustive, Posit::<16, 5, i16, 6>}
  test_exhaustive!{bposit_16_3_13_exhaustive, Posit::<16, 3, i16, 13>}
  test_exhaustive!{bposit_16_3_14_exhaustive, Posit::<16, 3, i16, 14>}
  test_exhaustive!{bposit_16_3_15_exhaustive, Posit::<16, 3, i16, 15>}
  test_exhaustive!{bposit_20_5_6_exhaustive, Posit::<20, 5, i32, 6>}

  test_proptest!{posit_64_32_proptest, Posit::<64, 24, i64>}
}
