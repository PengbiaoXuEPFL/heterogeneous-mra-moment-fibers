import Tier1.Defs
import Tier1.CoordinateDerivative
import Mathlib.Tactic.FinCases

namespace Tier1

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S]

theorem map_tensorMonomial {L : ℕ} (φ : R →ₐ[ℚ] S) (x : Signal L R)
    (I : List (Fin L)) :
    φ (tensorMonomial x I) = tensorMonomial (fun j => φ (x j)) I := by
  induction I with
  | nil => simp [tensorMonomial]
  | cons i I ih => simp [tensorMonomial, ih]

theorem map_rowEntry (φ : R →ₐ[ℚ] S) (r : Row5) (x : Signal 5 R) :
    φ (rowEntry r x) = rowEntry r (fun j => φ (x j)) := by
  cases r with
  | dihedral I => simp [rowEntry, dihedralEntry, map_tensorMonomial, view]; rfl
  | cyclic I => simp [rowEntry, cyclicEntry, map_tensorMonomial, shiftView]; rfl
  | folded a b => simp [rowEntry, foldedEntry, fold5, shiftView]

theorem map_modelMoment (φ : R →ₐ[ℚ] S) (r : Row5) (θ : Fin 17 → R) :
    φ (modelMoment r θ) = modelMoment r (fun j => φ (θ j)) := by
  simp only [modelMoment, mixture, map_sum, map_mul, map_rowEntry]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k <;> simp [parameterWeight]

/-- Evaluation of the formal polynomial recovers the measured tensor coordinate
at every normalized parameter value, including singular and zero-weight points. -/
theorem aeval_momentPolynomial (r : Row5) (θ : Fin 17 → R) :
    MvPolynomial.aeval θ (momentPolynomial r) = modelMoment r θ := by
  simpa [momentPolynomial] using map_modelMoment (MvPolynomial.aeval θ) r MvPolynomial.X

theorem moment_coordinate_hasDerivAt {m : ℕ} (rows : Fin m → Row5)
    (θ : Fin 17 → ℝ) (i : Fin m) (j : Fin 17) :
    HasDerivAt (fun t : ℝ => modelMoment (rows i) (Function.update θ j t))
      (jacobianAt rows θ i j) (θ j) := by
  simpa only [aeval_momentPolynomial, jacobianAt, formalJacobian, Matrix.map_apply] using
    polynomial_coordinate_hasDerivAt (momentPolynomial (rows i)) θ j

end Tier1
