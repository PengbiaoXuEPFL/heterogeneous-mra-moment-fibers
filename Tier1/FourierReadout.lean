import Tier1.FourierMode
import Tier1.Branches
import Tier1.Realization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

namespace Tier1
open scoped ComplexConjugate
noncomputable section

private def phase (q : ℂ) (j : Fin 5) := q ^ j.val

private theorem phase_add (q : ℂ) (hq : q^5 = 1) (a b : Fin 5) :
    phase q (a+b) = phase q a * phase q b := by
  unfold phase
  rw [Fin.val_add, ← pow_add]
  exact (pow_eq_pow_mod _ hq).symm

private theorem phase_neg (q : ℂ) (hq : q^5 = 1) (hn : ‖q‖ = 1) (a : Fin 5) :
    phase q (-a) = conj (phase q a) := by
  have h : phase q (-a) * phase q a = 1 := by rw [← phase_add q hq, neg_add_cancel]; rfl
  have hnorm : ‖phase q a‖ = 1 := by simp [phase, norm_pow, hn]
  rw [← Complex.inv_eq_conj hnorm]
  exact eq_inv_of_mul_eq_one_left h

private theorem fourier_shift (q : ℂ) (hq : q^5 = 1) (x : Signal 5 ℝ) (a : Fin 5) :
    fourier5 q (view (a,false) x) = phase q (-a) * fourier5 q x := by
  change (∑ j, (x (a+j) : ℂ) * phase q j) = phase q (-a) * ∑ j, (x j : ℂ) * phase q j
  rw [Finset.mul_sum]
  rw [← Equiv.sum_comp (Equiv.addLeft a) (fun j => phase q (-a) * ((x j : ℂ) * phase q j))]
  apply Finset.sum_congr rfl
  intro j _
  change _ = phase q (-a) * ((x (a+j) : ℂ) * phase q (a+j))
  rw [mul_left_comm, ← phase_add q hq, neg_add_cancel_left]

private theorem fourier_reflect (q : ℂ) (hq : q^5 = 1) (hn : ‖q‖ = 1) (x : Signal 5 ℝ) :
    fourier5 q (view (0,true) x) = conj (fourier5 q x) := by
  simp only [fourier5, map_sum, map_mul, Complex.conj_ofReal]
  rw [← Equiv.sum_comp (Equiv.neg (Fin 5)) (fun j => (x j : ℂ) * conj (q^j.val))]
  apply Finset.sum_congr rfl
  intro j _
  change (x (0-j) : ℂ) * phase q j = (x (-j) : ℂ) * conj (phase q (-j))
  rw [zero_sub, ← phase_neg q hq hn, neg_neg]

private theorem selector_shift (q : ℂ) (hq : q^5 = 1) (x : Signal 5 ℝ) (a : Fin 5) :
    selectorT (fourier5 q (view (a,false) x)) (fourier5 (q^2) (view (a,false) x)) =
    selectorT (fourier5 q x) (fourier5 (q^2) x) := by
  have hq2 : (q^2)^5 = 1 := by rw [pow_right_comm, hq, one_pow]
  rw [fourier_shift q hq, fourier_shift _ hq2]
  have hp : phase q (-a) ^ 3 * phase (q^2) (-a) = 1 := by
    unfold phase
    rw [pow_right_comm q 2, ← pow_add, pow_right_comm, hq, one_pow]
  unfold selectorT
  congr 1
  linear_combination (fourier5 q x)^3 * fourier5 (q^2) x * hp

/-- The selector is invariant under every measured dihedral view. -/
theorem selector_view (q : ℂ) (hq : q^5 = 1) (hn : ‖q‖ = 1) (x : Signal 5 ℝ) (g : Pose 5) :
    selectorT (fourier5 q (view g x)) (fourier5 (q^2) (view g x)) =
    selectorT (fourier5 q x) (fourier5 (q^2) x) := by
  obtain ⟨a,b⟩ := g
  cases b
  · exact selector_shift q hq x a
  · have h : view (a,true) x = view (0,true) (view (a,false) x) := by
      funext j
      simp [view, poseIndex, sub_eq_add_neg]
    have hq2 : (q^2)^5 = 1 := by rw [pow_right_comm, hq, one_pow]
    rw [h, fourier_reflect q hq hn, fourier_reflect (q^2) hq2 (by simp [norm_pow, hn])]
    rw [← selector_shift q hq x a]
    simp [selectorT, ← map_pow, ← map_mul]

abbrev FourIndices := Fin 5 × Fin 5 × Fin 5 × Fin 5

private def simpleTensor (x : Signal 5 ℝ) (t : FourIndices) : ℝ :=
  x t.1 * x t.2.1 * x t.2.2.1 * x t.2.2.2

/-- Real linear contraction of the fourth-order tensor with the frequency
tuple (2,1,1,1), in the unnormalized DFT convention. -/
def selectorReadout (q : ℂ) : (FourIndices → ℝ) →ₗ[ℝ] ℝ :=
  ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
    ((q^2)^a.val * q^b.val * q^c.val * q^d.val).re • LinearMap.proj (a,b,c,d)

private theorem readout_pure (q : ℂ) (x : Signal 5 ℝ) :
    selectorReadout q (simpleTensor x) = selectorT (fourier5 q x) (fourier5 (q^2) x) := by
  have h : (fourier5 q x)^3 * fourier5 (q^2) x =
      ∑ a : Fin 5, ∑ b : Fin 5, ∑ c : Fin 5, ∑ d : Fin 5,
        (↑(simpleTensor x (a,b,c,d)) : ℂ) * ((q^2)^a.val * q^b.val * q^c.val * q^d.val) := by
    simp only [fourier5, pow_succ _ 2, pow_two (∑ i : Fin 5, (x i : ℂ) * q^i.val),
      Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    apply Finset.sum_congr rfl; intro b _
    apply Finset.sum_congr rfl; intro c _
    apply Finset.sum_congr rfl; intro d _
    simp only [simpleTensor, Complex.ofReal_mul]
    ring
  rw [selectorT, h]
  simp [selectorReadout, Complex.re_sum, mul_comm]

/-- The mixture selector is explicitly a linear readout of the actual
dihedral fourth moments, with the same probability normalization. -/
theorem selector_from_measured {K : ℕ} (q : ℂ) (hq : q^5 = 1) (hn : ‖q‖ = 1)
    (w : Fin K → ℝ) (x : Fin K → Signal 5 ℝ) :
    selectorReadout q (fun t => mixture w x
      (fun y => dihedralEntry y [t.1,t.2.1,t.2.2.1,t.2.2.2])) =
      ∑ k, w k * selectorT (fourier5 q (x k)) (fourier5 (q^2) (x k)) := by
  have hprim : ∀ (y : Signal 5 ℝ) (t : FourIndices),
      tensorMonomial y [t.1,t.2.1,t.2.2.1,t.2.2.2] = simpleTensor y t := by
    intro y t
    simp [tensorMonomial, simpleTensor, mul_assoc]
  have h : (fun t : FourIndices => mixture w x
      (fun y => dihedralEntry y [t.1,t.2.1,t.2.2.1,t.2.2.2])) =
      ∑ k, w k • ((1/10 : ℝ) • ∑ g : Pose 5, simpleTensor (view g (x k))) := by
    funext t
    simp [mixture, dihedralEntry, hprim, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  rw [h]
  simp [map_sum, readout_pure, selector_view q hq hn, smul_eq_mul, Pose]

end
end Tier1
