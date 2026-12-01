import Tier1.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Tier1

open MvPolynomial
noncomputable section

/-- Chain rule in the free rational algebra, before any parameter evaluation. -/
theorem pderiv_substitute {m n : ℕ} (y : Fin m → MvPolynomial (Fin n) ℚ)
    (p : MvPolynomial (Fin m) ℚ) (j : Fin n) :
    pderiv j (aeval y p) = ∑ k, aeval y (pderiv k p) * pderiv j (y k) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [algebraMap_eq]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, pderiv_mul, map_add, add_mul, Finset.sum_add_distrib, hp]
    congr 1
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    · simp [pderiv_X, Pi.single_apply, apply_ite, ite_mul]

/-- Formal Jacobian of a vector of polynomials. -/
def polyJac {n m : ℕ} (f : Fin m → MvPolynomial (Fin n) ℚ) :
    Matrix (Fin m) (Fin n) (MvPolynomial (Fin n) ℚ) := fun i j => pderiv j (f i)

/-- Differentiating the three cleared equations expresses a common multiple
of the three extra rows as combinations of the sixteen base rows. -/
theorem differentiated_relations
    (y : Fin 16 → ParameterPolynomial) (c : Fin 3 → ParameterPolynomial)
    (d : MvPolynomial (Fin 16) ℚ) (t : Fin 3 → MvPolynomial (Fin 16) ℚ)
    (h : ∀ i, aeval y d * c i - aeval y (t i) = 0) :
    ∃ Q : Matrix (Fin 3) (Fin 16) ParameterPolynomial,
      aeval y d • polyJac c = Q * polyJac y := by
  refine ⟨fun i k => aeval y (pderiv k (t i)) - c i * aeval y (pderiv k d), ?_⟩
  apply Matrix.ext
  intro i j
  have hj := congrArg (pderiv j) (h i)
  simp only [map_sub, map_zero, pderiv_mul, pderiv_substitute] at hj
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, polyJac, sub_mul,
    Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  linear_combination hj

/-- Adjoin three independent output coordinates for the lower-right entries. -/
def borderEquation (d t : MvPolynomial (Fin 16) ℚ) (i : Fin 3) :
    MvPolynomial (Fin 16 ⊕ Fin 3) ℚ :=
  rename Sum.inl d * X (Sum.inr i) - rename Sum.inl t

theorem aeval_borderEquation {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : Fin 16 → R) (c : Fin 3 → R) (d t : MvPolynomial (Fin 16) ℚ) (i : Fin 3) :
    aeval (Sum.elim y c) (borderEquation d t i) = aeval y d * c i - aeval y t := by
  simp only [borderEquation, map_sub, map_mul, aeval_X, aeval_rename]
  rfl

private theorem pderiv_inr_rename (p : MvPolynomial (Fin 16) ℚ) (j : Fin 3) :
    pderiv (Sum.inr j) (rename (Sum.inl : Fin 16 → Fin 16 ⊕ Fin 3) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem borderEquation_partial (d t : MvPolynomial (Fin 16) ℚ) (i j : Fin 3) :
    pderiv (Sum.inr j) (borderEquation d t i) =
      if i = j then rename Sum.inl d else 0 := by
  by_cases h : i = j <;> simp [borderEquation, pderiv_inr_rename, h]

end
end Tier1
