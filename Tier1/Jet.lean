import Tier1.Realization
import Mathlib.Algebra.DualNumber

namespace Tier1

open MvPolynomial

/-- Seed one parameter coordinate with infinitesimal coefficient one. -/
def jetInput (θ : Fin 17 → ℚ) (j k : Fin 17) : DualNumber ℚ :=
  ⟨θ k, if k = j then 1 else 0⟩

/-- Evaluate the finite group average with dual rational numbers. -/
def momentTangent (r : Row5) (θ : Fin 17 → ℚ) (j : Fin 17) : ℚ :=
  (modelMoment r (jetInput θ j)).snd

private theorem jet_fst (θ : Fin 17 → ℚ) (j : Fin 17) (p : ParameterPolynomial) :
    (aeval (jetInput θ j) p).fst = aeval θ p := by
  exact comp_aeval_apply (jetInput θ j) (TrivSqZeroExt.fstHom ℚ ℚ ℚ) p

/-- The infinitesimal coefficient of an evaluated polynomial is its evaluated
formal partial derivative in the seeded coordinate. -/
theorem jet_snd (θ : Fin 17 → ℚ) (j : Fin 17) (p : ParameterPolynomial) :
    (aeval (jetInput θ j) p).snd = aeval θ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [jet_fst, jetInput, hp, mul_comm, add_comm]
    · simp [jet_fst, jetInput, hp, hi, mul_comm]

theorem jacobianAt_eq_tangent {m : ℕ} (rows : Fin m → Row5) (θ : Fin 17 → ℚ)
    (i : Fin m) (j : Fin 17) : jacobianAt rows θ i j = momentTangent (rows i) θ j := by
  rw [momentTangent, ← aeval_momentPolynomial]
  exact (jet_snd θ j (momentPolynomial (rows i))).symm

theorem jacobianAt_ratCast {m : ℕ} (rows : Fin m → Row5) (θ : Fin 17 → ℚ) :
    jacobianAt rows (fun k => (θ k : ℝ)) = (jacobianAt rows θ).map (Rat.castHom ℝ) := by
  ext i j
  exact (comp_aeval_apply θ (Algebra.ofId ℚ ℝ) (formalJacobian rows i j)).symm

end Tier1
