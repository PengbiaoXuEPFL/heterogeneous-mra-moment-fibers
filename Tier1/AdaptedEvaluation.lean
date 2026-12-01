import Tier1.Realization
import Tier1.AdaptedMoments
import Tier1.BorderPolynomials

namespace Tier1

open MvPolynomial
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

private theorem map_baseFeature (φ : R →ₐ[ℚ] S) (x : Signal 5 R) (i : Fin 16) :
    φ (baseFeature x i) = baseFeature (fun j => φ (x j)) i := by
  fin_cases i <;> simp [baseFeature, signalS, signalP, signalQ, map_rowEntry]

theorem map_baseMom (φ : R →ₐ[ℚ] S) (θ : Fin 17 → R) (i : Fin 16) :
    φ (baseMom θ i) = baseMom (fun j => φ (θ j)) i := by
  simp only [baseMom, mixture, map_sum, map_mul, map_baseFeature]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k <;> simp [parameterWeight]

theorem evaluated_model_hankel (θ : Fin 17 → R) :
    aeval θ (aeval (baseMom (X : Fin 17 → ParameterPolynomial)) hankelDet) =
    (momentH (baseMom θ)).det := by
  rw [aeval_hankelDet, AlgHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [momentH, AlgHom.mapMatrix_apply, Matrix.map_apply, map_baseMom]

end Tier1
