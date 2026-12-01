import Tier1.AdaptedMoments
import Tier1.Gram
import Tier1.BorderPolynomials

/-! # Gram identities on the normalized parameter space -/

namespace Tier1

variable {R : Type*} [CommRing R]

/-- The first three feature columns of the three-atom evaluation matrix. -/
def dcBasis (θ : Fin 17 → R) (k : Fin 3) : Fin 3 → R :=
  let s := signalS (parameterSignal θ k)
  ![1, s, s^2]

/-- The fourth or fifth feature column, selected by its quadratic observable. -/
def quadraticFeature (θ : Fin 17 → R) (q : Bool) (k : Fin 3) : R :=
  if q then signalQ (parameterSignal θ k) else signalP (parameterSignal θ k)

variable [Algebra ℚ R]

theorem model_hankel_eq_gram (θ : Fin 17 → R) :
    momentH (baseMom θ) = weightedH (parameterWeight θ) (dcBasis θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [momentH, baseMom, baseFeature, mixture, weightedH, weightedC, dcBasis,
      Fin.sum_univ_succ, parameterWeight] <;> ring

theorem model_border_eq_gram (θ : Fin 17 → R) (q : Bool) :
    momentB (baseMom θ) q = weightedB (parameterWeight θ) (dcBasis θ) (quadraticFeature θ q) := by
  funext j
  cases q <;> fin_cases j <;>
    simp [momentB, baseMom, baseFeature, mixture, weightedB, weightedC, dcBasis,
      quadraticFeature, Fin.sum_univ_succ] <;> ring

omit [Algebra ℚ R] in
theorem model_extra_eq_gram (θ : Fin 17 → R) (i : Fin 3) :
    extraMom θ i = weightedC (parameterWeight θ)
      (quadraticFeature θ (i == 2)) (quadraticFeature θ (i != 0)) := by
  fin_cases i <;>
    simp [extraMom, extraFeature, mixture, weightedC, quadraticFeature, Fin.sum_univ_succ] <;> ring

/-- The three bordered minors vanish for every choice of the fifteen signal
entries and two free weights, with the third weight equal to one minus their sum. -/
theorem moment_border_relations (θ : Fin 17 → R) (i : Fin 3) :
    (momentH (baseMom θ)).det * extraMom θ i - cofactorContraction (baseMom θ) i = 0 := by
  simp only [cofactorContraction, model_hankel_eq_gram, model_border_eq_gram, model_extra_eq_gram]
  exact weighted_border _ _ _ _

end Tier1
