import Tier1.TensorSymmetry
import Tier1.AdaptedEvaluation
import Tier1.Coordinates
import Tier1.MomentRelations
import Tier1.HankelWitness
import Tier1.RankTransfer

/-! # The global fourth-order defect for three dihedral components of length five -/
namespace Tier1

open MvPolynomial
noncomputable section

private abbrev basePolys : Fin 16 → ParameterPolynomial := baseMom X
private abbrev extraPolys : Fin 3 → ParameterPolynomial := extraMom X

/-- The output-space polynomials vanish after substitution of the measured moments. -/
theorem observed_borderEquation_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    (θ : Fin 17 → R) (i : Fin 3) :
    aeval (Sum.elim (baseMom θ) (extraMom θ)) (borderEquation hankelDet (borderNumerator i) i) = 0 := by
  rw [aeval_borderEquation, aeval_hankelDet, aeval_borderNumerator]
  exact moment_border_relations θ i

private theorem differentiated_observed_relations :
    ∃ Q : Matrix (Fin 3) (Fin 16) ParameterPolynomial,
      aeval basePolys hankelDet • polyJac extraPolys = Q * polyJac basePolys := by
  apply differentiated_relations basePolys extraPolys hankelDet borderNumerator
  intro i
  rw [aeval_hankelDet, aeval_borderNumerator]
  exact moment_border_relations X i

private def baseMixMatrix : Matrix (Fin 19) (Fin 16) ParameterPolynomial :=
  fun i j => C (baseCoeff i j)
private def extraMixMatrix : Matrix (Fin 19) (Fin 3) ParameterPolynomial :=
  fun i j => C (extraCoeff i j)

private theorem raw_jacobian_from_adapted :
    formalJacobian d4Rows = baseMixMatrix * polyJac basePolys + extraMixMatrix * polyJac extraPolys := by
  apply Matrix.ext
  intro i j
  have he := congrArg (pderiv j) (raw_from_adapted i (X : Fin 17 → ParameterPolynomial))
  simpa only [formalJacobian, momentPolynomial, map_add, map_sum, algebraMap_eq,
    pderiv_C_mul, Matrix.add_apply, Matrix.mul_apply, baseMixMatrix, extraMixMatrix, polyJac,
    basePolys, extraPolys] using he

theorem d4_rank_regular {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F)
    (h : (momentH (baseMom θ)).det ≠ 0) : (jacobianAt d4Rows θ).rank ≤ 16 := by
  obtain ⟨_, hE⟩ := differentiated_observed_relations
  apply rank16_on_regular (aeval θ).toRingHom hE raw_jacobian_from_adapted
  exact (evaluated_model_hankel θ).trans_ne h

/-- Every maximal minor of the measured nineteen-by-seventeen polynomial Jacobian
vanishes identically in the full normalized parameter ring. -/
theorem d4_all_maximal_minors_zero (r : Fin 17 → Fin 19) (c : Fin 17 → Fin 17) :
    ((formalJacobian d4Rows).submatrix r c).det = 0 := by
  obtain ⟨_, hE⟩ := differentiated_observed_relations
  exact det17_polynomial_zero hE raw_jacobian_from_adapted model_hankel_ne_zero r c

theorem d4_rank_everywhere {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F) :
    (jacobianAt d4Rows θ).rank ≤ 16 :=
  rank16_of_minor_vanishing (aeval θ).toRingHom d4_all_maximal_minors_zero

theorem ordered_d4_rank_everywhere {m : ℕ} {F : Type*} [Field F] [Algebra ℚ F]
    (I : Fin m → List (Fin 5)) (h : ∀ i, 1 ≤ (I i).length ∧ (I i).length ≤ 4)
    (θ : Fin 17 → F) : (jacobianAt (fun i => Row5.dihedral (I i)) θ).rank ≤ 16 :=
  (rank_ordered_d4_le I h θ).trans (d4_rank_everywhere θ)

end
end Tier1
