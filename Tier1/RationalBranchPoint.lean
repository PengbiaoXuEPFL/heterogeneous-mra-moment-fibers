import Tier1.FourierMode
import Tier1.Branches
import Mathlib.Tactic.LinearCombination

/-! # Positive rational time samples for the seven branch conditions
Adding a constant to a signal changes only its DC Fourier coefficient. This
allows three distinct DC labels and identical nonzero-frequency modes. -/
namespace Tier1

open scoped ComplexConjugate

/-- The three signals have respective constant backgrounds 3, 4 and 5. -/
def rationalTimeSignal (k : Fin 3) : Signal 5 ℚ :=
  let c : ℚ := 3 + k.val
  ![c+2, c+1, c, c, c]

theorem rationalTimeSignal_positive : ∀ k j, 0 < rationalTimeSignal k j := by decide +kernel

theorem rationalTimeSignal_dc : ∀ k, (∑ j, rationalTimeSignal k j) = ![18,23,28] k := by
  decide +kernel

noncomputable section

private theorem fifth_sum {q : ℂ} (hq : IsPrimitiveRoot q 5) :
    q^4 + q^3 + q^2 + q + 1 = 0 := by
  have hg := hq.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at hg
  linear_combination hg

private theorem time_mode {q : ℂ} (hq : IsPrimitiveRoot q 5) (k : Fin 3) :
    fourier5 q (fun j => (rationalTimeSignal k j : ℝ)) = 2 + q := by
  have hg := fifth_sum hq
  fin_cases k <;> norm_num [fourier5, Fin.sum_univ_succ, rationalTimeSignal]
  · linear_combination 3*hg
  · linear_combination 4*hg
  · linear_combination 5*hg

/-- Reduce the two imaginary-part tests by the degree-four cyclotomic relation. -/
private theorem cubic_difference_product {q : ℂ} (hq : IsPrimitiveRoot q 5) :
    let u := cubicU (2+q) (2+q^2)
    let v := cubicV (2+q) (2+q^2)
    ((u-conj u)*(v-conj v))^2 = 2000 := by
  have hg := fifth_sum hq
  have hc : conj q = q^4 := by
    rw [← Complex.inv_eq_conj (hq.norm'_eq_one (by decide))]
    apply Eq.symm
    apply eq_inv_of_mul_eq_one_left
    simpa only [pow_succ] using hq.pow_eq_one
  have hc2 : conj (q^2) = q^3 := by
    rw [map_pow, hc]
    calc
      (q^4)^2 = q^3 * q^5 := by ring
      _ = q^3 := by rw [hq.pow_eq_one, mul_one]
  have hz₁ : conj (2+q) = 2+q^4 := by rw [map_add, map_ofNat, hc]
  have hz₂ : conj (2+q^2) = 2+q^3 := by rw [map_add, map_ofNat, hc2]
  have udiff (x y : ℂ) : cubicU x y - conj (cubicU x y) = x^2*conj y - (conj x)^2*y := by
    simp only [cubicU, map_mul, map_pow, Complex.conj_conj]
  have vdiff (x y : ℂ) : cubicV x y - conj (cubicV x y) = x*y^2 - conj x*(conj y)^2 := by
    simp only [cubicV, map_mul, map_pow]
  let a := 6*q^3 + 2*q^2 + 8*q + 4
  let b := -2*q^3 + 6*q^2 + 4*q + 2
  have hu : cubicU (2+q) (2+q^2) - conj (cubicU (2+q) (2+q^2)) = a := by
    rw [udiff, hz₁, hz₂]
    unfold a
    linear_combination (-q^6 + q^5 - 2*q^4 + 2*q^3 - 4*q^2 + 4*q - 4) * hg
  have hv : cubicV (2+q) (2+q^2) - conj (cubicV (2+q) (2+q^2)) = b := by
    rw [vdiff, hz₁, hz₂]
    unfold b
    linear_combination (-q^6 + q^5 - 4*q^3 + 2*q^2 + 2*q - 2) * hg
  have hp : a*b = 40*q^3 + 40*q^2 + 20 := by
    unfold a b
    linear_combination (-12*q^2 + 44*q - 12) * hg
  dsimp only
  rw [hu, hv, hp]
  linear_combination (1600*q^2 + 1600*q - 1600) * hg

private theorem not_real_of_difference {z : ℂ} (h : z - conj z ≠ 0) : z.im ≠ 0 := by
  intro hz
  apply h
  apply Complex.ext <;> simp [hz]

/-- Every nonempty sign flip has nonzero cleared numerator at the displayed
strictly positive time-domain signals, evaluated with the paper's forward DFT. -/
theorem rational_time_seven_nonzero (S : Finset (Fin 3)) (hS : S.Nonempty) :
    flipNumerator branchWeights
      (fun k => fourier5 negativeRoot5 (fun j => (rationalTimeSignal k j : ℝ)))
      (fun k => fourier5 (negativeRoot5^2) (fun j => (rationalTimeSignal k j : ℝ))) S ≠ 0 := by
  let q := negativeRoot5
  have hq : IsPrimitiveRoot q 5 := negativeRoot5_primitive
  simp only [time_mode negativeRoot5_primitive,
    time_mode (negativeRoot5_primitive.pow_of_coprime 2 (by decide))]
  let u := cubicU (2+q) (2+q^2)
  let v := cubicV (2+q) (2+q^2)
  have hh : ((u-conj u)*(v-conj v))^2 = 2000 := cubic_difference_product hq
  have hu : u.im ≠ 0 := not_real_of_difference (by intro h; rw [h] at hh; norm_num at hh)
  have hv : v.im ≠ 0 := not_real_of_difference (by intro h; rw [h] at hh; norm_num at hh)
  have hn : Complex.normSq (2+q^2) ≠ 0 := by
    intro h
    have hz := Complex.normSq_eq_zero.mp h
    apply hv
    simp [v, cubicV, hz]
  have wpos : 0 < ∑ i ∈ S, branchWeights i :=
    Finset.sum_pos (fun i _ => branchWeights_normalized.1 i) hS
  have hfact : flipNumerator branchWeights (fun _ => (2+q)) (fun _ => (2+q^2)) S =
      (2 * u.im * v.im * (Complex.normSq (2+q^2))^2) * ∑ i ∈ S, branchWeights i := by
    unfold flipNumerator
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin]
    change (2 * _ * u.im * v.im) * _ ^ 2 = _
    ring
  exact hfact ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hu) hv)
    (pow_ne_zero _ hn)) wpos.ne'

end
end Tier1
