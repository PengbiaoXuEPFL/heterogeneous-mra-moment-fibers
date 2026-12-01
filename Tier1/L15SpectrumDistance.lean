import Tier1.BezoutCoefficients
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Spectrum and orbit matching for the rational length-fifteen witness -/

namespace Tier1

open Polynomial

noncomputable def signalPolynomial15 (x : Signal 15 ℚ) : ℚ[X] :=
  ∑ j : Fin 15, C (x j) * X ^ j.val

noncomputable def crtPolynomial (mirror : Bool) (k : Fin 2) : ℚ[X] :=
  signalPolynomial15 (crtSignal mirror k)

noncomputable def bezoutA (mirror : Bool) (k : Fin 2) : ℚ[X] :=
  signalPolynomial15 (bezoutACoeff mirror k)

noncomputable def bezoutB (mirror : Bool) (k : Fin 2) : ℚ[X] :=
  signalPolynomial15 (bezoutBCoeff mirror k)

private theorem crtSignal_eq_table : ∀ (s : Bool) (k : Fin 2), crtSignal s k = crtTable s k := by
  intro s k
  funext j
  exact (by decide +kernel : ∀ s k j, crtSignal s k j = crtTable s k j) s k j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem crt_bezout (mirror : Bool) (k : Fin 2) :
    bezoutA mirror k * crtPolynomial mirror k + bezoutB mirror k * (X ^ 15 - 1) = 1 := by
  cases mirror <;> fin_cases k <;> apply Polynomial.funext <;> intro t <;>
    simp [bezoutA, bezoutB, crtPolynomial, crtSignal_eq_table, signalPolynomial15,
      crtTable, bezoutACoeff, bezoutBCoeff, Fin.sum_univ_succ] <;> ring

/-- Each entire signal polynomial is nonvanishing at every fifteenth root of unity. -/
theorem crt_full_spectrum (mirror : Bool) (k : Fin 2) (z : ℂ) (hz : z ^ 15 = 1) :
    (crtPolynomial mirror k).eval₂ (Rat.castHom ℂ) z ≠ 0 := by
  intro h
  have he := congrArg (Polynomial.eval₂ (Rat.castHom ℂ) z) (crt_bezout mirror k)
  simp [h, hz] at he

/-- Unnormalized DFT with the negative-exponent convention of §1. -/
noncomputable def crtDFT (mirror : Bool) (k : Fin 2) (f : Fin 15) : ℂ :=
  ∑ j : Fin 15, (crtSignal mirror k j : ℂ) *
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / 15)) ^ (f.val * j.val)

theorem crt_dft_ne_zero (mirror : Bool) (k : Fin 2) (f : Fin 15) : crtDFT mirror k f ≠ 0 := by
  let ξ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / 15))
  have hξ : ξ ^ 15 = 1 := by
    have h := (Complex.isPrimitiveRoot_exp 15 (by decide)).pow_eq_one
    simpa [ξ, Complex.exp_neg, inv_pow] using congrArg Inv.inv h
  have hz : (ξ ^ f.val) ^ 15 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul, hξ, one_pow]
  have h := crt_full_spectrum mirror k (ξ ^ f.val) hz
  simpa [crtPolynomial, signalPolynomial15, Polynomial.eval₂_finset_sum, crtDFT, ξ, ← pow_mul] using h

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem crt_pair_costs : ∀ i j : Fin 2, orbitDistSq (crtSignal false i) (crtSignal true j) =
    (!![(216 : ℚ) / 25, 16 / 25; 16 / 25, 360 / 25] : Matrix (Fin 2) (Fin 2) ℚ) i j := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem crt_matchingDistSq : matchingDistSq (crtSignal false) (crtSignal true) = 16 / 25 := by
  decide +kernel

end Tier1
