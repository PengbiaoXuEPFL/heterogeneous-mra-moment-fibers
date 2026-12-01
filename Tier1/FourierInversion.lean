import Tier1.FourierMode
import Tier1.Branches

/-! # Realization of the two complex modes by the positive real signals -/

namespace Tier1

open scoped ComplexConjugate
noncomputable section

private theorem inverse_root : negativeRoot5⁻¹ = negativeRoot5 ^ 4 := by
  symm
  apply eq_inv_of_mul_eq_one_left
  exact negativeRoot5_primitive.pow_eq_one

private theorem positive_phase (j : Fin 5) :
    Complex.exp (((2 * Real.pi * j.val / 5 : ℝ) : ℂ) * Complex.I) =
      (negativeRoot5 ^ 4) ^ j.val := by
  rw [← inverse_root]
  simp only [negativeRoot5, Complex.exp_neg, inv_inv, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem inverse_sample (dc : ℝ) (a b : ℂ) (j : Fin 5) :
    (inverseFourier5 dc a b j : ℂ) =
      (dc + a * (negativeRoot5 ^ 4) ^ j.val + conj a * (negativeRoot5 ^ 1) ^ j.val +
       b * (negativeRoot5 ^ 3) ^ j.val + conj b * (negativeRoot5 ^ 2) ^ j.val) / 5 := by
  have hc : conj (negativeRoot5 ^ 4) = negativeRoot5 := by
    rw [← inverse_root, Complex.inv_eq_conj (negativeRoot5_primitive.norm'_eq_one (by decide)),
      Complex.conj_conj]
  have hp : (negativeRoot5 ^ 4)^2 = negativeRoot5 ^ 3 := by
    rw [← pow_mul]
    exact pow_eq_pow_mod 8 negativeRoot5_primitive.pow_eq_one
  have h1 : conj ((negativeRoot5 ^ 4) ^ j.val) = negativeRoot5 ^ j.val := by rw [map_pow, hc]
  have h2 : conj (((negativeRoot5 ^ 4) ^ j.val)^2) = (negativeRoot5^2)^j.val := by
    rw [map_pow, h1, pow_right_comm]
  have h3 : ((negativeRoot5 ^ 4)^j.val)^2 = (negativeRoot5^3)^j.val := by
    rw [pow_right_comm, hp]
  simp only [inverseFourier5, positive_phase]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.re_eq_add_conj, map_mul, h1, h2, pow_one]
  rw [h3]
  ring

private def modeSum (m : ℕ) : ℂ := ∑ j : Fin 5, (negativeRoot5 ^ m) ^ j.val

private theorem modeSum_eq (m : ℕ) : modeSum m = if 5 ∣ m then 5 else 0 := by
  by_cases hd : 5 ∣ m
  · simp [modeSum, hd, (negativeRoot5_primitive.pow_eq_one_iff_dvd m).mpr hd]
  · rw [if_neg hd, modeSum, Fin.sum_univ_eq_sum_range]
    have h := geom_sum_mul (negativeRoot5 ^ m) 5
    have h₅ : (negativeRoot5 ^ m)^5 = 1 := by rw [pow_right_comm, negativeRoot5_primitive.pow_eq_one, one_pow]
    rw [h₅, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr <| mt
      (negativeRoot5_primitive.pow_eq_one_iff_dvd m).mp hd)

private theorem phase_product (r s j : ℕ) :
    (negativeRoot5 ^ r)^j * (negativeRoot5 ^ s)^j = (negativeRoot5 ^ (r+s))^j := by
  rw [pow_add, mul_pow]

private theorem inverse_mode (n : ℕ) (dc : ℝ) (a b : ℂ) :
    fourier5 (negativeRoot5 ^ n) (inverseFourier5 dc a b) =
      (dc * modeSum n + a * modeSum (4+n) + conj a * modeSum (1+n) +
        b * modeSum (3+n) + conj b * modeSum (2+n)) / 5 := by
  simp only [fourier5, inverse_sample, div_mul_eq_mul_div, add_mul, mul_assoc, phase_product]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, modeSum]

theorem fourier_inverse_dc (dc : ℝ) (z₁ z₂ : ℂ) :
    fourier5 1 (inverseFourier5 dc z₁ z₂) = dc := by
  simpa [modeSum_eq] using inverse_mode 0 dc z₁ z₂

theorem fourier_inverse_first (dc : ℝ) (z₁ z₂ : ℂ) :
    fourier5 negativeRoot5 (inverseFourier5 dc z₁ z₂) = z₁ := by
  simpa [modeSum_eq] using inverse_mode 1 dc z₁ z₂

theorem fourier_inverse_second (dc : ℝ) (z₁ z₂ : ℂ) :
    fourier5 (negativeRoot5 ^ 2) (inverseFourier5 dc z₁ z₂) = z₂ := by
  simpa [modeSum_eq] using inverse_mode 2 dc z₁ z₂

end
end Tier1
