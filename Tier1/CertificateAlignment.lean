import Tier1.Witness
import Tier1.Jet
import Tier1.HankelWitness

/-! # Source of the five integer matrices

Each entry check evaluates the finite-group formula itself over rational dual
numbers. The last two inputs are the free weights, so the third component
contributes its negative weight derivative automatically. -/
namespace Tier1

private def tangentRow (c : CertCase) (i : Fin c.size) : Prop :=
  ∀ j : Fin c.size, (c.A i j : ℚ) =
    60 * momentTangent (c.rows (c.pickRow i)) auditPoint (c.pickCol j)

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem d4_alignment (i : Fin 16) : tangentRow .d4 i := by
  fin_cases i <;> unfold tangentRow <;> decide +kernel
private theorem d5_alignment (i : Fin 17) : tangentRow .d5 i := by
  fin_cases i <;> unfold tangentRow <;> decide +kernel
private theorem known_alignment (i : Fin 15) : tangentRow .known i := by
  fin_cases i <;> unfold tangentRow <;> decide +kernel
private theorem c4_alignment (i : Fin 17) : tangentRow .c4 i := by
  fin_cases i <;> unfold tangentRow <;> decide +kernel
private theorem fold_alignment (i : Fin 13) : tangentRow .fold i := by
  fin_cases i <;> unfold tangentRow <;> decide +kernel

/-- Equality of the full selected integer matrix, entry for entry, with sixty
times the normalized model's formal Jacobian at the specified rational point. -/
theorem certificate_source (c : CertCase) :
    c.A.map (Int.cast : ℤ → ℚ) =
      (60 : ℚ) • (jacobianAt c.rows auditPoint).submatrix c.pickRow c.pickCol := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Matrix.submatrix_apply,
    jacobianAt_eq_tangent]
  cases c with
  | d4 => exact d4_alignment i j
  | d5 => exact d5_alignment i j
  | known => exact known_alignment i j
  | c4 => exact c4_alignment i j
  | fold => exact fold_alignment i j

end Tier1
