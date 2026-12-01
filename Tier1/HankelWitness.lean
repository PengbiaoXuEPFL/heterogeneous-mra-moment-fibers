import Tier1.AdaptedEvaluation
import Mathlib.Tactic.NormNum

namespace Tier1

open MvPolynomial

/-- The point in §10 and in the three length-five control calculations.
The two free weight coordinates are 1/6 and 1/3, giving final weight 1/2. -/
def auditPoint : Fin 17 → ℚ :=
  ![4,5,1,6,5, 1,3,7,1,2, 5,1,1,6,6, 1/6,1/3]

private theorem audit_dc (n : ℕ) :
    (∑ k : Fin 3, parameterWeight auditPoint k * (signalS (parameterSignal auditPoint k))^n) =
       (1/6 : ℚ)*21^n + (1/3)*14^n + (1/2)*19^n := by
  have hs (k : Fin 3) : signalS (parameterSignal auditPoint k) = ![21,14,19] k := by
    fin_cases k <;> norm_num [signalS, parameterSignal, auditPoint, Fin.sum_univ_succ]
  simp_rw [hs]
  rw [Fin.sum_univ_three]
  change (1/6 : ℚ)*21^n + (1/3)*14^n + (1-1/6-1/3)*19^n = _
  norm_num

/-- Full evaluation, from the 17 free parameters through the four measured DC
moments to the Hankel determinant. -/
theorem model_hankel_at_auditPoint :
    aeval auditPoint (aeval (baseMom (X : Fin 17 → ParameterPolynomial)) hankelDet) = 1225/9 := by
  rw [evaluated_model_hankel]
  have mh : momentH (baseMom auditPoint) =
      (!![1,53/3,958/3; 53/3,958/3,17663/3; 958/3,17663/3,331138/3] :
        Matrix (Fin 3) (Fin 3) ℚ) := by
    have h₁ := audit_dc 1
    have h₂ := audit_dc 2
    have h₃ := audit_dc 3
    have h₄ := audit_dc 4
    norm_num at h₁ h₂ h₃ h₄
    ext i j
    fin_cases i <;> fin_cases j <;> first | rfl | exact h₁ | exact h₂ | exact h₃ | exact h₄
  rw [mh, Matrix.det_fin_three]
  change 1 * (958/3) * (331138/3) - 1 * (17663/3) * (17663/3) -
    (53/3) * (53/3) * (331138/3) + (53/3) * (17663/3) * (958/3) +
    (958/3) * (53/3) * (17663/3) - (958/3) * (958/3) * (958/3) = (1225/9 : ℚ)
  norm_num

theorem model_hankel_ne_zero :
    aeval (baseMom (X : Fin 17 → ParameterPolynomial)) hankelDet ≠ 0 := by
  intro h
  have hz := model_hankel_at_auditPoint
  rw [h, map_zero] at hz
  norm_num at hz

end Tier1
