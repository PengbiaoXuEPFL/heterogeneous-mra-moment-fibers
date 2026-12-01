import Tier1.Defs
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-! # The first-moment equality for two-channel folding -/

namespace Tier1

theorem folded_means_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x : Signal 5 R) :
    foldedEntry x 1 0 = foldedEntry x 0 1 := by
  simp [foldedEntry, fold5, shiftView, Fin.sum_univ_succ, Fin.reduceSub]
  ring

theorem fold_first_moment_eq {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 17 → R) :
    modelMoment (fold4Rows 0) θ = modelMoment (fold4Rows 1) θ := by
  unfold modelMoment mixture
  apply Finset.sum_congr rfl
  intro k _
  exact congrArg (parameterWeight θ k * ·) (folded_means_eq _)

private def collapseFoldRow : Fin 14 → Fin 13 := Fin.cases (motive := fun _ => Fin 13) 0 id

private theorem rank_le_of_repeated_row {F : Type*} [Field F] (J : Matrix (Fin 14) (Fin 17) F)
    (he : ∀ j, J 0 j = J 1 j) : J.rank ≤ 13 := by
  let T : Matrix (Fin 13) (Fin 17) F := J.submatrix Fin.succ id
  have h : J = T.submatrix collapseFoldRow id := by
    apply Matrix.ext
    intro i j
    refine Fin.cases (motive := fun a => J a j = T (collapseFoldRow a) j) ?_ ?_ i
    · exact he j
    · intro a
      rfl
  calc
    J.rank = (T.submatrix collapseFoldRow id).rank :=
      congrArg (fun M : Matrix (Fin 14) (Fin 17) F => M.rank) h
    _ ≤ T.rank := Matrix.rank_submatrix_le collapseFoldRow (Equiv.refl (Fin 17)) T
    _ ≤ 13 := T.rank_le_height

theorem fold_rank_everywhere {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F) :
    (jacobianAt fold4Rows θ).rank ≤ 13 := by
  apply rank_le_of_repeated_row
  intro j
  have hp : momentPolynomial (fold4Rows 0) = momentPolynomial (fold4Rows 1) :=
    fold_first_moment_eq (MvPolynomial.X : Fin 17 → ParameterPolynomial)
  exact congrArg (fun p : ParameterPolynomial => MvPolynomial.aeval θ (MvPolynomial.pderiv j p)) hp

end Tier1
