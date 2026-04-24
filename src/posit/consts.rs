use super::*;
use crate::underlying::const_as;

impl<
  const N: u32,
  const ES: u32,
  Int: crate::Int,
  const RS: u32,
> Posit<N, ES, Int, RS> {
  /// Zero (`0`), the additive identity element.
  pub const ZERO: Self = Self(Int::ZERO);

  /// NAR is the `0b1000...` bit pattern, appropriately sign-extended. This is that number
  /// represented as an i128 (max width of any Int).
  const NAR_I128: i128 = i128::MIN >> (128 - Int::BITS + Self::JUNK_BITS);

  /// Not-a-real (`NaR`).
  //
  // Represented by the bit pattern `0b1000...0`.
  pub const NAR: Self = Self(const_as(Self::NAR_I128));

  /// One (`1`), the additive identity element.
  //
  // Represented by the bit pattern `0b0100...0`.
  pub const ONE: Self = Self(const_as(-(Self::NAR_I128 >> 1)));

  /// Negative one (`-1`).
  //
  // Represented by the bit pattern `0b1100...0`.
  pub const MINUS_ONE: Self = Self(const_as(Self::NAR_I128 >> 1));

  /// Greatest representable value, equal to `-MIN`.
  //
  // Represented by the bit pattern `0b0111...1`.
  pub const MAX: Self = Self(const_as(!Self::NAR_I128));

  /// Smallest representable value, equal to `-MAX`.
  ///
  /// Not to be confused with the smallest *absolute value*, i.e. [`Self::MIN_POSITIVE`].
  //
  // Represented by the bit pattern `0b100...01`.
  pub const MIN: Self = Self(const_as(Self::NAR_I128 + 1));

  /// Smallest *positive* value, equal to `-MAX_NEGATIVE`.
  //
  // Represented by the bit pattern `0b000...01`.
  pub const MIN_POSITIVE: Self = Self(Int::ONE);

  /// Largest *negative* value, equal to `-MIN_POSITIVE`.
  //
  // Represented by the bit pattern `0b1111...1`.
  pub const MAX_NEGATIVE: Self = Self(const_as(-1));

  /// The largest *consecutive* integer value, that is: integers in the range `0 ..= Self::INT_MAX`
  /// are exactly representable as a posit of this type.
  ///
  /// Standard: "[**pIntMax**](https://posithub.org/docs/posit_standard-2.pdf#subsection.3.2)".
  ///
  /// # Example
  ///
  /// ```
  /// # use fast_posit::*;
  /// assert_eq!(p8::INT_MAX, 1 << 4);
  /// assert_eq!(p16::INT_MAX, 1 << 10);
  /// assert_eq!(p32::INT_MAX, 1 << 23);
  /// assert_eq!(p64::INT_MAX, 1 << 48);
  /// ```
  pub const INT_MAX: Int = Self::int_max();

  const fn int_max() -> Int {
    // If a (positive) power of two is representable as a posit, it looks like this:
    //
    //   0b0_11…10_ee_000000…
    //
    // A 0 sign bit, a positive `regime` represented by a sequence of `regime + 1` 1s terminated by
    // a 0, then `ES` exponent bits, then 0s all the way through the end for the fraction bits.
    //
    // To figure out what's the maximum integer such that all numbers from 0 to that integer are
    // exactly representable as a posit, let's work by induction by thinking like this: the number
    // `1` is always representable as a posit. Then, if a positive power of two `1 << power` is
    // representable as a posit, the next number is representable if
    //
    //   0b0_11…10_ee_000…001000…
    //
    // is representable as a posit, where there are `power - 1` 0s in the fraction before the 1.
    //
    // If this is the case, then all the numbers up to the next power of two are also representable
    //
    //   0b0_11…10_ee_000…010000…
    //   0b0_11…10_ee_000…011000…
    //   0b0_11…10_ee_000…100000…
    //   …
    //
    // But we also know that the number of fraction bits is `N - 1 - (regime + 1) - 1 - ES`.
    // Therefore, if this number is smaller than `power`, then we cannot represent the integer
    // after `1 << power` as a posit without rounding, meaning `1 << power` is the largest
    // consecutive integer representable as this posit.
    //
    // So we just iterate through powers of two until we find the biggest representable `power`;
    // the answer is `1 << power`.
    let mut power = 0;
    while power < Int::BITS {
      let regime = power >> ES;
      // If not even enough bits to represent the regime and exponent fields, this is `INT_MAX`.
      if Self::BITS < regime + ES + 3 {
        return const_as::<i128, Int>(1 << power)
      }
      // Otherwise we have `fraction_bits` left over, if we cannot represent the next integer, this
      // is `INT_MAX`.
      let fraction_bits = Self::BITS - regime - ES - 3;
      if fraction_bits < power {
        return const_as::<i128, Int>(1 << power)
      }
      power += 1
    }
    unreachable!()
  }

  /// The number of bits of precision for the fractional part, near ±1 (the fovea).
  ///
  /// Because posits have tapered accuracy (meaning more bits of precision are allocated to values
  /// near ±1 than to values near the edges of the dynamic range), the number of bits of precision
  /// in the fractional part of the number is not constant. This is the *highest* amount of bits
  /// possible, for values near ±1.
  ///
  /// For the number of bits of precision near the edges of the dynamic range, see
  /// [`Self::FRACTION_BITS_WORST`].
  pub const FRACTION_BITS_BEST: u32 = {
    let min_regime_bits = if Self::RS < 2 {Self::RS} else {2};
    let sign_regime_exponent_bits = 1 + min_regime_bits + Self::ES;
    if Self::BITS > sign_regime_exponent_bits {Self::BITS - sign_regime_exponent_bits} else {0}
  };

  /// The number of bits of precision for the fractional part, near the edges of the dynamic range
  /// (at ±[MAX](Self::MAX) or ±[MIN_POSITIVE](Self::MIN_POSITIVE)).
  ///
  /// Because posits have tapered accuracy (meaning more bits of precision are allocated to values
  /// near ±1 than to values near the edges of the dynamic range), the number of bits of precision
  /// in the fractional part of the number is not constant. This is the *lowest* amount of bits
  /// possible, for values near the edges of the dynamic range.
  ///
  /// If this is not a b-posit (i.e. if [`RS`](Self::RS) == [`BITS`](Self::BITS)), then this is 0.
  /// Otherwise, it *may or may not* be 0.
  ///
  /// A corollary is that there is no "twilight zone" of geometric rounding at the edges of the
  /// range if and only if [`FRACTION_BITS_WORST`](Self::FRACTION_BITS_WORST) > 0.
  ///
  /// For the number of bits of precision near ±1, see [`Self::FRACTION_BITS_BEST`].
  pub const FRACTION_BITS_WORST: u32 = {
    let max_regime_bits = if Self::RS < Self::BITS - 1 {Self::RS} else {Self::BITS - 1};
    let sign_regime_exponent_bits = 1 + max_regime_bits + Self::ES;
    if Self::BITS > sign_regime_exponent_bits {Self::BITS - sign_regime_exponent_bits} else {0}
  };

  /// The maximum (absolute value of the) regime.
  ///
  /// It is equal to 1 less than the maximum length of the regime, therefore equal to
  /// `Self::BITS - 2` or `Self::RS`, whichever is larger.
  pub(crate) const MAX_REGIME: u32 = {
    // Clarifying: for a non-bounded posit, with positive sign, the least and greatest positive
    // posits are respectively
    //
    //   MIN_POSITIVE = 0b0_000…001 = run of N-2 0s = regime of -(N-2)
    //   MAX          = 0b0_111…111 = run of N-1 1s = regime of +(N-2)
    //
    // For a bounded posit (with e.g. `RS == 4`, with positive sign, the least and greatest
    // positive posits are respectively
    //
    //   0b0_0000_00…01 = run of RS 0s, followed by 00…01 = *next  posit* to regime of -RS
    //   0b0_1111_11…11 = run of RS 1s, followed by 11…11 = *prior posit* to regime of +RS
    //
    // The negative case is symmetrical.
    if RS >= N - 2 {N - 2} else {RS}
  };

  /// A number such that 2 <sup>[`MAX_EXP`]</sup> ≤ [`MAX`] < 2 <sup>([`MAX_EXP`] + 1)</sup>.
  /// Since [`MIN`] is always exactly -[`MAX`], we also have -2 <sup>([`MAX_EXP`] + 1)</sup> 
  /// < [`MIN`] ≤ -2 <sup>[`MAX_EXP`]</sup>.
  ///
  /// For non-bounded posits, [`MAX`] is exactly 2 ^ [`MAX_EXP`]. However, for b-posits it may or
  /// may not be so, depending on whether [`FRACTION_BITS_WORST`] is 0 or not. In particular:
  ///
  ///   - [`MAX`] = 2 ^ [`MAX_EXP`] × (2 - 2 ^ -[`FRACTION_BITS_WORST`]).
  ///
  /// Since this establishes a bound on the value of any posit, it is very useful to deduce bounds
  /// in many different places: 
  ///
  ///   - On the value of `self.decode_regular().exp`.
  ///   - On the possible range of `exp`s resulting from adding, multiplying, dividing, taking the
  ///     square root, etc, of any posit.
  ///   - On the possible inputs of `encode_regular_round`.
  ///   - On the `SIZE` of a quire compatible with `Self`.
  ///   - Etc.
  ///
  /// [`MAX`]: Self::MAX
  /// [`MIN`]: Self::MIN
  /// [`MAX_EXP`]: Self::MAX_EXP
  /// [`FRACTION_BITS_WORST`]: Self::FRACTION_BITS_WORST
  pub(crate) const MAX_EXP: Int = {
    // We know that
    //
    //   MAX = 0b0111…111
    //
    // If there are no fraction bits in this value, that is, if we have `FRACTION_BITS_WORSE == 0`
    // (which is automatically the case for regular posits with no bounded regime), then `MAX` is
    // a power of two.
    let max_exp: i32 = if Self::FRACTION_BITS_WORST == 0 {
      // There are no fraction bits, so the whole value is sign, regime, and (possibly) exponent
      // bits. Let's see how many exponent bits we have, and how many were clipped off (note that
      // in the case of a regular posit, all bits are regime bits, so all exponent bits are
      // clipped off).
      let len_exponent_bits = if Self::RS < Self::BITS - 1 {Self::BITS - 1 - Self::RS} else {0};
      let clipped_exponent_bits = Self::ES - len_exponent_bits;
      // So we simply have `MAX_REGIME << ES` plus `exponent_at_max`.
      let exponent_at_max = (-1i32 << clipped_exponent_bits) % (1 << Self::ES);
      ((Self::MAX_REGIME as i32) << Self::ES) + exponent_at_max
    }
    // Otherwise the values, with the fields `r`egime, `e`xponent, and `f`raction highlighted,
    // are (using an example RS=4, ES=3):
    //
    //   MAX = 0b0_1111_111_11…11
    //             rrrr_eee_fffff
    //
    // The maximum exponent is therefore `MAX_REGIME << ES` minus 1. However, `MAX` will no
    // longer correspond exactly to 2 to the power of that value; in fact `MAX` is closer to 2
    // to the power of `MAX_REGIME << ES` (the next posit, if we happened to have one extra bit,
    // would be it).
    else {
      ((Self::MAX_REGIME as i32) << Self::ES) - 1
    };
    const_as(max_exp)
  };

  /// A number such that 2 <sup>[`MIN_EXP`]</sup> ≤ [`MIN_POSITIVE`]
  /// < 2 <sup>([`MIN_EXP`] + 1)</sup>. Since [`MAX_NEGATIVE`] is always exactly
  /// -[`MIN_POSITIVE`], we also have -2 <sup>([`MIN_EXP`] + 1)</sup> < [`MAX_NEGATIVE`]
  /// ≤ -2 <sup>[`MIN_EXP`]</sup>.
  ///
  /// For non-bounded posits, [`MIN_POSITIVE`] is exactly 2 ^ [`MIN_EXP`]. However, for b-posits it
  /// may or may not be so, depending on whether [`FRACTION_BITS_WORST`] is 0 or not. In
  /// particular:
  ///
  ///   - [`MIN_POSITIVE`] = 2 ^ [`MIN_EXP`], if [`FRACTION_BITS_WORST`] = 0.
  ///   - [`MIN_POSITIVE`] = 2 ^ [`MIN_EXP`] × (1 + 2 ^ -[`FRACTION_BITS_WORST`]), if [`FRACTION_BITS_WORST`] × 0.
  ///
  /// Since this establishes a bound on the value of any posit, it is very useful to deduce bounds
  /// in many different places: 
  ///
  ///   - On the value of `self.decode_regular().exp`.
  ///   - On the possible range of `exp`s resulting from adding, multiplying, dividing, taking the
  ///     square root, etc, of any posit.
  ///   - On the possible inputs of `encode_regular_round`.
  ///   - On the `SIZE` of a quire compatible with `Self`.
  ///   - Etc.
  ///
  /// [`MIN_POSITIVE`]: Self::MIN_POSITIVE
  /// [`MAX_NEGATIVE`]: Self::MAX_NEGATIVE
  /// [`MIN_EXP`]: Self::MIN_EXP
  /// [`FRACTION_BITS_WORST`]: Self::FRACTION_BITS_WORST
  pub(crate) const MIN_EXP: Int = {
    // We know that
    //
    //   MIN_POSITIVE = 0b000…001
    //
    // If there are no fraction bits in this value, that is, if we have `FRACTION_BITS_WORSE == 0`
    // (which is automatically the case for regular posits with no bounded regime), then
    // `MIN_POSITIVE` is a power of two, and exactly equal to `1 / MAX`.
    let min_exp: i32 = if Self::FRACTION_BITS_WORST == 0 {
      -const_as::<Int, i32>(Self::MAX_EXP)
    }
    // Otherwise the values, with the fields `r`egime, `e`xponent, and `f`raction highlighted,
    // are (using an example RS=4, ES=3):
    //
    //   MIN_POSITIVE = 0b0_0000_000_00…01
    //                      rrrr_eee_fffff
    //
    // The minimum exponent is therefore `MAX_REGIME << ES`. However, `MIN_POSITIVE` will no longer
    // correspond exactly to 2 to the power of that value (the next posit, if we happened to have
    // one extra bit, would be it).
    else {
      -(Self::MAX_REGIME as i32) << Self::ES
    };
    const_as(min_exp)
  };
}

#[cfg(test)]
#[allow(overflowing_literals)]
mod tests {
  use super::*;

  use malachite::rational::Rational;

  #[test]
  fn zero() {
    assert_eq!(
      Posit::<16, 2, i16>::ZERO.to_bits(),
      0,
    );
    assert_eq!(
      Posit::<10, 1, i16>::ZERO.to_bits(),
      0,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::ZERO),
      Ok(Rational::from(0)),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::ZERO.to_bits(),
      0,
    );
  }

  #[test]
  fn nar() {
    assert_eq!(
      Posit::<16, 2, i16>::NAR.to_bits(),
      0b1000_0000_0000_0000,
    );
    assert_eq!(
      Posit::<10, 1, i16>::NAR.to_bits(),
      0b111111_10_0000_0000,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::NAR),
      Err(super::rational::IsNaR),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::NAR.to_bits(),
      0b1000_0000_0000_0000,
    );
  }

  #[test]
  fn min_positive() {
    assert_eq!(
      Posit::<16, 2, i16>::MIN_POSITIVE.to_bits(),
      0b0000_0000_0000_0001,
    );
    assert_eq!(
      Posit::<10, 1, i16>::MIN_POSITIVE.to_bits(),
      0b000000_00_0000_0001,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::MIN_POSITIVE),
      Ok(Rational::from_signeds(1, (1i64 << 2).pow(10 - 2))),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::MIN_POSITIVE.to_bits(),
      0b000000_00_0000_0001,
    );
  }

  #[test]
  fn max() {
    assert_eq!(
      Posit::<16, 2, i16>::MAX.to_bits(),
      0b0111_1111_1111_1111,
    );
    assert_eq!(
      Posit::<10, 1, i16>::MAX.to_bits(),
      0b000000_01_1111_1111,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::MAX),
      Ok(Rational::from((1i64 << 2).pow(10 - 2))),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::MAX.to_bits(),
      0b0111_1111_1111_1111,
    );
  }

  #[test]
  fn max_negative() {
    assert_eq!(
      Posit::<16, 2, i16>::MAX_NEGATIVE.to_bits(),
      0b1111_1111_1111_1111,
    );
    assert_eq!(
      Posit::<10, 1, i16>::MAX_NEGATIVE.to_bits(),
      0b111111_11_1111_1111,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::MAX_NEGATIVE),
      Ok(-Rational::from_signeds(1, (1i64 << 2).pow(10 - 2))),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::MAX_NEGATIVE.to_bits(),
      0b1111_1111_1111_1111,
    );
  }

  #[test]
  fn min() {
    assert_eq!(
      Posit::<16, 2, i16>::MIN.to_bits(),
      0b1000_0000_0000_0001,
    );
    assert_eq!(
      Posit::<10, 1, i16>::MIN.to_bits(),
      0b111111_10_0000_0001,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::MIN),
      Ok(-Rational::from((1i64 << 2).pow(10 - 2))),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::MIN.to_bits(),
      0b1000_0000_0000_0001,
    );
  }

  #[test]
  fn one() {
    assert_eq!(
      Posit::<16, 2, i16>::ONE.to_bits(),
      0b0100_0000_0000_0000,
    );
    assert_eq!(
      Posit::<10, 1, i16>::ONE.to_bits(),
      0b000000_01_0000_0000,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::ONE),
      Ok(Rational::from(1)),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::ONE.to_bits(),
      0b0100_0000_0000_0000,
    );
  }

  #[test]
  fn minus_one() {
    assert_eq!(
      Posit::<16, 2, i16>::MINUS_ONE.to_bits(),
      0b1100_0000_0000_0000,
    );
    assert_eq!(
      Posit::<10, 1, i16>::MINUS_ONE.to_bits(),
      0b111111_11_0000_0000,
    );
    assert_eq!(
      Rational::try_from(Posit::<10, 1, i16>::MINUS_ONE),
      Ok(-Rational::from(1)),
    );
    assert_eq!(
      Posit::<16, 5, i16, 6>::MINUS_ONE.to_bits(),
      0b1100_0000_0000_0000,
    );
  }

  #[test]
  fn int_max() {
    fn b_exhaustive<const N: u32, const ES: u32, Int: crate::Int, const RS: u32>() {
      use crate::RoundInto;
      // All numbers from 0 to INT_MAX round-trip losslessly to posit
      let int_max: i32 = const_as(Posit::<N, ES, Int>::INT_MAX);
      for int in 0 ..= int_max {
        let posit: Posit::<N, ES, Int> = int.round_into();
        let re_int: i32 = posit.round_into();
        assert_eq!(int, re_int)
      }
      // The number immediately after doesn't
      let int_invalid: i32 = int_max + 1;
      let posit_invalid: Posit::<N, ES, Int> = int_invalid.round_into();
      let re_int_invalid: i32 = posit_invalid.round_into();
      assert_ne!(int_invalid, re_int_invalid)
    }
    fn exhaustive<const N: u32, const ES: u32, Int: crate::Int>() {
      b_exhaustive::<N, ES, Int, N>()
    }

    exhaustive::<10, 0, i16>();
    exhaustive::<10, 1, i16>();
    exhaustive::<10, 2, i16>();
    exhaustive::<10, 3, i16>();
    exhaustive::<8, 0, i8>();
    exhaustive::<8, 2, i8>();
    exhaustive::<16, 2, i16>();
    exhaustive::<32, 2, i32>();
    exhaustive::<3, 0, i8>();
    exhaustive::<4, 0, i8>();
    exhaustive::<4, 1, i8>();
    b_exhaustive::<8, 3, i8, 6>();
    b_exhaustive::<16, 5, i16, 6>();
    b_exhaustive::<20, 5, i32, 6>();
  }

  #[test]
  fn fraction_bits_best() {
    assert_eq!(Posit::<16, 2, i16>::FRACTION_BITS_BEST, 16 - 3 - 2);
    assert_eq!(Posit::<10, 1, i16>::FRACTION_BITS_BEST, 10 - 3 - 1);
    assert_eq!(Posit::<16, 5, i16, 6>::FRACTION_BITS_BEST, 16 - 3 - 5);
    assert_eq!(Posit::<8, 5, i16, 4>::FRACTION_BITS_BEST, 0);
  }

  #[test]
  fn fraction_bits_worst() {
    assert_eq!(Posit::<16, 2, i16>::FRACTION_BITS_WORST, 0);
    assert_eq!(Posit::<10, 1, i16>::FRACTION_BITS_WORST, 0);
    assert_eq!(Posit::<16, 5, i16, 6>::FRACTION_BITS_WORST, 4);
    assert_eq!(Posit::<8, 5, i16, 4>::FRACTION_BITS_WORST, 0);
  }

  #[test]
  fn max_exp() {
    assert_eq!(Posit::<16, 2, i16>::MAX_EXP, 56);
    assert_eq!(Posit::<10, 1, i16>::MAX_EXP, 8 << 1);
    assert_eq!(Posit::<16, 5, i16, 6>::MAX_EXP, (6 << 5) - 1);
    assert_eq!(Posit::<8, 5, i16, 4>::MAX_EXP, ((4-1) << 5) + 0b11100);
    assert_eq!(Posit::<8, 3, i16, 4>::MAX_EXP, ((4-1) << 3) + 0b111);
  }

  #[test]
  fn max_exp_and_max() {
    fn test<const N: u32, const ES: u32, const RS: u32>() {
      use malachite::base::num::arithmetic::traits::PowerOf2;
      let max = Posit::<N, ES, i16, RS>::MAX;
      let min = Posit::<N, ES, i16, RS>::MIN;
      let e = i64::from(Posit::<N, ES, i16, RS>::MAX_EXP);
      let f = i64::from(Posit::<N, ES, i16, RS>::FRACTION_BITS_WORST);
      assert_eq!(
        Rational::try_from(max),
        Ok(Rational::power_of_2(e) * (Rational::from(2) - Rational::power_of_2(-f))),
      );
      assert_eq!(Rational::try_from(max), Rational::try_from(min).map(|x| -x));
    }
    test::<16, 2, 16>();
    test::<10, 1, 10>();
    test::<16, 5, 6>();
    test::<8, 5, 4>();
    test::<8, 3, 4>();
  }

  #[test]
  fn min_exp() {
    assert_eq!(Posit::<16, 2, i16>::MIN_EXP, -56);
    assert_eq!(Posit::<10, 1, i16>::MIN_EXP, -8 << 1);
    assert_eq!(Posit::<16, 5, i16, 6>::MIN_EXP, (-6 << 5) + 0);
    assert_eq!(Posit::<8, 5, i16, 4>::MIN_EXP, (-4 << 5) + 0b00100);
    assert_eq!(Posit::<8, 3, i16, 4>::MIN_EXP, (-4 << 3) + 0b001);
  }

  #[test]
  fn min_exp_and_min_positive() {
    fn test<const N: u32, const ES: u32, const RS: u32>() {
      use malachite::base::num::arithmetic::traits::PowerOf2;
      let min_positive = Posit::<N, ES, i16, RS>::MIN_POSITIVE;
      let max_negative = Posit::<N, ES, i16, RS>::MAX_NEGATIVE;
      let e = i64::from(Posit::<N, ES, i16, RS>::MIN_EXP);
      let f = i64::from(Posit::<N, ES, i16, RS>::FRACTION_BITS_WORST);
      assert_eq!(
        Rational::try_from(min_positive),
        Ok(Rational::power_of_2(e) * (Rational::from(1) + if f == 0 {Rational::from(0)} else {Rational::power_of_2(-f)})),
      );
      assert_eq!(Rational::try_from(min_positive), Rational::try_from(max_negative).map(|x| -x));
    }
    test::<16, 2, 16>();
    test::<10, 1, 10>();
    test::<16, 5, 6>();
    test::<8, 5, 4>();
    test::<8, 3, 4>();
  }

  //

  /// Aux function: the max value of an n-bit posit with 2-bit exponent (as per the standard).
  /// max = -min = 1/min_positive = -1/max_negative.
  fn std_max(n: u32) -> Rational {
    use malachite::base::num::arithmetic::traits::PowerOf2;
    let n = i64::from(n);
    Rational::power_of_2(4*n - 8)
  }

  macro_rules! std_tests {
    ($t:ident) => {
      mod $t {
        use super::*;
        use malachite::base::num::arithmetic::traits::{Reciprocal, PowerOf2};

        #[test]
        fn zero() {
          assert_eq!(crate::$t::ZERO.try_into(), Ok(Rational::from(0)));
        }

        #[test]
        fn nar() {
          assert_eq!(Rational::try_from(crate::$t::NAR), Err(super::rational::IsNaR));
        }

        #[test]
        fn min_positive() {
          assert_eq!(crate::$t::MIN_POSITIVE.try_into(), Ok(std_max(crate::$t::BITS).reciprocal()));
        }

        #[test]
        fn max() {
          assert_eq!(crate::$t::MAX.try_into(), Ok(std_max(crate::$t::BITS)));
        }

        #[test]
        fn max_negative() {
          assert_eq!(crate::$t::MAX_NEGATIVE.try_into(), Ok(-std_max(crate::$t::BITS).reciprocal()));
        }

        #[test]
        fn min() {
          assert_eq!(crate::$t::MIN.try_into(), Ok(-std_max(crate::$t::BITS)));
        }

        #[test]
        fn one() {
          assert_eq!(crate::$t::ONE.try_into(), Ok(Rational::from(1)));
        }

        #[test]
        fn minus_one() {
          assert_eq!(crate::$t::MINUS_ONE.try_into(), Ok(-Rational::from(1)));
        }

        #[test]
        fn max_exp() {
          assert_eq!(
            Rational::try_from(crate::$t::MAX),
            Ok(Rational::power_of_2(const_as::<_, i64>(crate::$t::MAX_EXP))),
          );
        }

        #[test]
        fn fraction_bits_best() {
          assert_eq!(crate::$t::FRACTION_BITS_BEST, crate::$t::BITS - 3 - 2);
        }

        #[test]
        fn fraction_bits_worst() {
          assert_eq!(crate::$t::FRACTION_BITS_WORST, 0);
        }
      }
    };
  }

  std_tests!{p8}
  std_tests!{p16}
  std_tests!{p32}
  std_tests!{p64}
}