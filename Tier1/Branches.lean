import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The two cubic branches and the quartic selector in §10 -/

namespace Tier1

open scoped ComplexConjugate
noncomputable section

def cubicU (z₁ z₂ : ℂ) : ℂ := z₁^2 * conj z₂

def cubicV (z₁ z₂ : ℂ) : ℂ := z₁ * z₂^2

def selectorT (z₁ z₂ : ℂ) : ℝ := (z₁^3 * z₂).re

/-- Clearing all three second-mode powers gives a polynomial in the weights
and the real and imaginary parts of the Fourier modes. -/
def flipNumerator (w : Fin 3 → ℝ) (z₁ z₂ : Fin 3 → ℂ) (S : Finset (Fin 3)) : ℝ :=
  ∑ i ∈ S, (2 * w i * (cubicU (z₁ i) (z₂ i)).im * (cubicV (z₁ i) (z₂ i)).im) *
    ∏ k ∈ Finset.univ.erase i, Complex.normSq (z₂ k)

theorem normSq_mul_selector (z₁ z₂ : ℂ) :
    Complex.normSq z₂ * selectorT z₁ z₂ = (cubicU z₁ z₂ * cubicV z₁ z₂).re := by
  have h : cubicU z₁ z₂ * cubicV z₁ z₂ = (Complex.normSq z₂ : ℂ) * (z₁^3 * z₂) := by
    rw [← Complex.mul_conj]
    unfold cubicU cubicV
    ring
  rw [h, Complex.re_ofReal_mul]
  rfl

theorem conjugate_selector_difference (u v : ℂ) :
    (u * conj v).re - (u * v).re = 2 * u.im * v.im := by
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Two candidate Fourier lifts share their second-mode powers and U. On
the specified subset, the competing lift conjugates V. -/
structure BranchLift (z₁ z₂ z₁' z₂' : Fin 3 → ℂ) (S : Finset (Fin 3)) : Prop where
  power : ∀ i, Complex.normSq (z₂' i) = Complex.normSq (z₂ i)
  sameU : ∀ i, cubicU (z₁' i) (z₂' i) = cubicU (z₁ i) (z₂ i)
  signV : ∀ i, cubicV (z₁' i) (z₂' i) =
    if i ∈ S then conj (cubicV (z₁ i) (z₂ i)) else cubicV (z₁ i) (z₂ i)

private theorem local_flip_difference {z₁ z₂ z₁' z₂' : Fin 3 → ℂ} {S : Finset (Fin 3)}
    (h : BranchLift z₁ z₂ z₁' z₂' S) (i : Fin 3) :
    Complex.normSq (z₂ i) * (selectorT (z₁' i) (z₂' i) - selectorT (z₁ i) (z₂ i)) =
      if i ∈ S then 2 * (cubicU (z₁ i) (z₂ i)).im * (cubicV (z₁ i) (z₂ i)).im else 0 := by
  rw [mul_sub, ← h.power i, normSq_mul_selector, h.power i, normSq_mul_selector, h.sameU, h.signV]
  by_cases hi : i ∈ S
  · simpa only [if_pos hi] using conjugate_selector_difference (cubicU (z₁ i) (z₂ i)) _
  · simp [hi]

/-- Competing mixture minus original mixture, with all denominators cleared.
The identity holds even if a second-mode power vanishes. -/
theorem cleared_branch_difference (w : Fin 3 → ℝ) {z₁ z₂ z₁' z₂' : Fin 3 → ℂ}
    {S : Finset (Fin 3)} (h : BranchLift z₁ z₂ z₁' z₂' S) :
    (∏ i, Complex.normSq (z₂ i)) *
        ((∑ i, w i * selectorT (z₁' i) (z₂' i)) - ∑ i, w i * selectorT (z₁ i) (z₂ i)) =
      flipNumerator w z₁ z₂ S := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, flipNumerator]
  conv_rhs => rw [← show Finset.univ.filter (fun i : Fin 3 => i ∈ S) = S from by ext; simp]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.prod_erase_mul Finset.univ (fun k => Complex.normSq (z₂ k)) (Finset.mem_univ i)]
  rw [← mul_sub]
  calc
    _ = (∏ k ∈ Finset.univ.erase i, Complex.normSq (z₂ k)) * w i *
          (Complex.normSq (z₂ i) * (selectorT (z₁' i) (z₂' i) - selectorT (z₁ i) (z₂ i))) := by ring
    _ = _ := by rw [local_flip_difference h]; split <;> ring

/-- The single-label increment from keeping U and conjugating V. -/
def flipIncrement (w : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  2 * w * (cubicU z₁ z₂).im * (cubicV z₁ z₂).im / Complex.normSq z₂

theorem branch_difference (w : Fin 3 → ℝ) {z₁ z₂ z₁' z₂' : Fin 3 → ℂ}
    {S : Finset (Fin 3)} (h : BranchLift z₁ z₂ z₁' z₂' S) (hz : ∀ i, Complex.normSq (z₂ i) ≠ 0) :
    ((∑ i, w i * selectorT (z₁' i) (z₂' i)) - ∑ i, w i * selectorT (z₁ i) (z₂ i)) =
      ∑ i ∈ S, flipIncrement (w i) (z₁ i) (z₂ i) := by
  rw [← Finset.sum_sub_distrib]
  conv_rhs => rw [← show Finset.univ.filter (fun i : Fin 3 => i ∈ S) = S from by ext; simp]
  simp only [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_sub]
  have hd := local_flip_difference h i
  by_cases hi : i ∈ S
  · rw [if_pos hi] at hd ⊢
    rw [flipIncrement, eq_div_iff (hz i)]
    calc
      _ = w i * (Complex.normSq (z₂ i) * (selectorT (z₁' i) (z₂' i) - selectorT (z₁ i) (z₂ i))) := by ring
      _ = _ := by rw [hd]; ring
  · rw [if_neg hi] at hd ⊢
    rw [((mul_eq_zero.mp hd).resolve_left (hz i)), mul_zero]

/-- Three weights and four rectangular Fourier coordinates per label. -/
inductive BranchCoordinate where
  | weight (i : Fin 3)
  | re₁ (i : Fin 3)
  | im₁ (i : Fin 3)
  | re₂ (i : Fin 3)
  | im₂ (i : Fin 3)
  deriving DecidableEq

def branchCoordinatePoint (w : Fin 3 → ℝ) (z₁ z₂ : Fin 3 → ℂ) : BranchCoordinate → ℝ
  | .weight i => w i
  | .re₁ i => (z₁ i).re
  | .im₁ i => (z₁ i).im
  | .re₂ i => (z₂ i).re
  | .im₂ i => (z₂ i).im

/-- A polynomial over ℚ for every cleared branch difference. -/
def flipPolynomial (S : Finset (Fin 3)) : MvPolynomial BranchCoordinate ℚ :=
  let a (i : Fin 3) : MvPolynomial BranchCoordinate ℚ := MvPolynomial.X (BranchCoordinate.re₁ i)
  let b (i : Fin 3) : MvPolynomial BranchCoordinate ℚ := MvPolynomial.X (BranchCoordinate.im₁ i)
  let c (i : Fin 3) : MvPolynomial BranchCoordinate ℚ := MvPolynomial.X (BranchCoordinate.re₂ i)
  let d (i : Fin 3) : MvPolynomial BranchCoordinate ℚ := MvPolynomial.X (BranchCoordinate.im₂ i)
  ∑ i ∈ S, 2 * MvPolynomial.X (.weight i) *
    (2*a i*b i*c i - (a i^2-b i^2)*d i) *
    (2*a i*c i*d i + b i*(c i^2-d i^2)) *
    ∏ k ∈ Finset.univ.erase i, (c k^2+d k^2)

theorem eval_flipPolynomial (w : Fin 3 → ℝ) (z₁ z₂ : Fin 3 → ℂ) (S : Finset (Fin 3)) :
    MvPolynomial.aeval (branchCoordinatePoint w z₁ z₂) (flipPolynomial S) = flipNumerator w z₁ z₂ S := by
  simp only [flipPolynomial, map_sum, map_mul, map_sub, map_pow, map_add, map_prod, map_ofNat,
    MvPolynomial.aeval_X, branchCoordinatePoint, flipNumerator]
  apply Finset.sum_congr rfl
  intro i _
  simp only [cubicU, cubicV, pow_two, Complex.mul_im, Complex.mul_re, Complex.conj_re,
    Complex.conj_im, Complex.normSq_apply]
  ring

def branchA : ℂ := ⟨24/25,7/25⟩
def branchB : ℂ := ⟨12/13,5/13⟩
def signedB (flip : Bool) : ℂ := if flip then conj branchB else branchB
def paperZ₁ (flip : Bool) : ℂ := branchA^2 * signedB flip
def paperZ₂ (flip : Bool) : ℂ := conj branchA * (signedB flip)^2
def branchWeights : Fin 3 → ℝ := ![1/7,2/7,4/7]
def branchDC : Fin 3 → ℝ := ![10,11,12]

private theorem normSq_a : Complex.normSq branchA = 1 := by
  norm_num [Complex.normSq_apply, branchA]
private theorem normSq_b : Complex.normSq branchB = 1 := by
  norm_num [Complex.normSq_apply, branchB]
private theorem normSq_signed (flip : Bool) : Complex.normSq (signedB flip) = 1 := by
  cases flip <;> simp [signedB, normSq_b]

theorem paper_unit_powers (flip : Bool) :
    Complex.normSq (paperZ₁ flip) = 1 ∧ Complex.normSq (paperZ₂ flip) = 1 := by
  simp [paperZ₁, paperZ₂, map_pow, normSq_a, normSq_signed]

/-- These explicit Fourier modes realize both choices of the cubic phase. -/
theorem paper_branch_cubics (flip : Bool) :
    cubicU (paperZ₁ flip) (paperZ₂ flip) = branchA^5 ∧
    cubicV (paperZ₁ flip) (paperZ₂ flip) = if flip then conj (branchB^5) else branchB^5 := by
  constructor
  · calc
      _ = branchA^5 * (signedB flip * conj (signedB flip))^2 := by
        simp only [cubicU, paperZ₁, paperZ₂, map_mul, map_pow, Complex.conj_conj]; ring
      _ = _ := by rw [Complex.mul_conj, normSq_signed]; simp
  · calc
      _ = (signedB flip)^5 * (branchA * conj branchA)^2 := by unfold cubicV paperZ₁ paperZ₂; ring
      _ = _ := by rw [Complex.mul_conj, normSq_a]; cases flip <;> simp [signedB]

theorem paper_branch_lift (S : Finset (Fin 3)) :
    BranchLift (fun _ => paperZ₁ false) (fun _ => paperZ₂ false)
      (fun i => paperZ₁ (decide (i ∈ S))) (fun i => paperZ₂ (decide (i ∈ S))) S where
  power i := (paper_unit_powers _).2.trans (paper_unit_powers _).2.symm
  sameU i := (paper_branch_cubics _).1.trans (paper_branch_cubics _).1.symm
  signV i := by rw [(paper_branch_cubics _).2, (paper_branch_cubics false).2]; simp

private theorem paper_cubic_im_pos : 0 < (branchA^5).im ∧ 0 < (branchB^5).im := by
  norm_num [branchA, branchB, pow_succ, Complex.mul_re, Complex.mul_im]

theorem branchWeights_normalized : (∀ i, 0 < branchWeights i) ∧ ∑ i, branchWeights i = 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num [branchWeights]
  · rw [Fin.sum_univ_three]
    change (1/7 + 2/7 + 4/7 : ℝ) = 1
    norm_num

/-- All seven nonempty subsets are separated at the same rational Fourier point. -/
theorem paper_seven_numerators_positive (S : Finset (Fin 3)) (hS : S.Nonempty) :
    0 < flipNumerator branchWeights (fun _ => paperZ₁ false) (fun _ => paperZ₂ false) S := by
  unfold flipNumerator
  apply Finset.sum_pos _ hS
  intro i _
  rw [(paper_branch_cubics false).1, (paper_branch_cubics false).2]
  simp only [Bool.false_eq_true, ↓reduceIte, (paper_unit_powers false).2,
    Finset.prod_const_one, mul_one]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (branchWeights_normalized.1 i))
    paper_cubic_im_pos.1) paper_cubic_im_pos.2

/-- Each of the seven rational-coefficient polynomials is nonzero in its
polynomial ring, as certified by their common evaluation above. -/
theorem nonempty_flipPolynomial_ne_zero (S : Finset (Fin 3)) (hS : S.Nonempty) :
    flipPolynomial S ≠ 0 := by
  intro h
  have hp := (eval_flipPolynomial branchWeights (fun _ => paperZ₁ false)
    (fun _ => paperZ₂ false) S).trans_gt (paper_seven_numerators_positive S hS)
  simp only [h, map_zero, lt_self_iff_false] at hp

theorem nonempty_flip_count : ((Finset.univ : Finset (Finset (Fin 3))).erase ∅).card = 7 := by
  decide +kernel

/-- For each realized competitor the measured quartic selector strictly increases. -/
theorem paper_seven_mixture_differences (S : Finset (Fin 3)) (hS : S.Nonempty) :
    (∑ i, branchWeights i * selectorT (paperZ₁ false) (paperZ₂ false)) <
      ∑ i, branchWeights i *
        selectorT (paperZ₁ (decide (i ∈ S))) (paperZ₂ (decide (i ∈ S))) := by
  have hd := cleared_branch_difference branchWeights (paper_branch_lift S)
  simp only [(paper_unit_powers false).2, Finset.prod_const_one, one_mul] at hd
  exact sub_pos.mp (hd.trans_gt (paper_seven_numerators_positive S hS))

/-- Positive-exponent inverse DFT on a conjugate-symmetric pair, with the
unnormalized forward-transform convention and the 1/5 inverse factor. -/
def inverseFourier5 (dc : ℝ) (z₁ z₂ : ℂ) (j : Fin 5) : ℝ :=
  let phase := Complex.exp (((2 * Real.pi * j.val / 5 : ℝ) : ℂ) * Complex.I)
  (dc + 2 * (z₁ * phase).re + 2 * (z₂ * phase^2).re) / 5

theorem inverseFourier5_pos {dc : ℝ} {z₁ z₂ : ℂ} (hd : 4 < dc)
    (h₁ : Complex.normSq z₁ = 1) (h₂ : Complex.normSq z₂ = 1) (j : Fin 5) :
    0 < inverseFourier5 dc z₁ z₂ j := by
  let phase := Complex.exp (((2 * Real.pi * j.val / 5 : ℝ) : ℂ) * Complex.I)
  have hp : ‖phase‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hn {z : ℂ} (hz : Complex.normSq z = 1) : ‖z‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at hz
    nlinarith [norm_nonneg z]
  have ha := (abs_le.mp (Complex.abs_re_le_norm (z₁ * phase))).1
  have hb := (abs_le.mp (Complex.abs_re_le_norm (z₂ * phase^2))).1
  rw [norm_mul, hn h₁, hp, one_mul] at ha
  rw [norm_mul, norm_pow, hn h₂, hp, one_pow, one_mul] at hb
  change 0 < (dc + 2 * (z₁ * phase).re + 2 * (z₂ * phase^2).re) / 5
  linarith

theorem paper_signals_positive (i : Fin 3) (flip : Bool) (j : Fin 5) :
    0 < inverseFourier5 (branchDC i) (paperZ₁ flip) (paperZ₂ flip) j := by
  apply inverseFourier5_pos _ (paper_unit_powers flip).1 (paper_unit_powers flip).2
  fin_cases i <;> norm_num [branchDC]

end
end Tier1
