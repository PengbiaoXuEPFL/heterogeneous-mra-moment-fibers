import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Three-atom Gram identities

The vanishing minor proof pads the rectangular factors with one zero column
and one zero row. It works over a commutative ring without cancellation or
division. An independent four-by-four cofactor identity describes the border. -/

namespace Tier1

open Matrix
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R]

theorem det_through_three (A : Matrix (Fin 4) (Fin 3) R)
    (B : Matrix (Fin 3) (Fin 4) R) : (A * B).det = 0 := by
  let A' : Matrix (Fin 4) (Fin 4) R := fun i => Fin.cons 0 (A i)
  let B' : Matrix (Fin 4) (Fin 4) R := Fin.cons 0 B
  have hp : A * B = A' * B' := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_succ, A', B']
  rw [hp, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero 0 (fun _ => rfl), zero_mul]

def weightedGram {n : Type*} (w : Fin 3 → R) (V : Matrix (Fin 3) n R) : Matrix n n R :=
  Vᵀ * Matrix.diagonal w * V

/-- The row and column selections may differ, and may even repeat indices. -/
theorem gram_minor {n : Type*} (w : Fin 3 → R) (V : Matrix (Fin 3) n R)
    (r c : Fin 4 → n) : ((weightedGram w V).submatrix r c).det = 0 :=
  det_through_three ((Vᵀ * Matrix.diagonal w).submatrix r id) (V.submatrix id c)

def weightedC (w a b : Fin 3 → R) : R := ∑ k, w k * a k * b k

def weightedH (w : Fin 3 → R) (v : Matrix (Fin 3) (Fin 3) R) : Matrix (Fin 3) (Fin 3) R :=
  fun i j => weightedC w (fun k => v k i) (fun k => v k j)

def weightedB (w : Fin 3 → R) (v : Matrix (Fin 3) (Fin 3) R) (a : Fin 3 → R) : Fin 3 → R :=
  fun i => weightedC w (fun k => v k i) a

theorem weightedGram_apply {n : Type*} (w : Fin 3 → R) (V : Matrix (Fin 3) n R) (i j : n) :
    weightedGram w V i j = weightedC w (fun k => V k i) (fun k => V k j) := by
  change (∑ k, (Vᵀ * Matrix.diagonal w) i k * V k j) = _
  simp [weightedC, Matrix.mul_diagonal, mul_comm]

def bordered (H : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) (c : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![H 0 0, H 0 1, H 0 2, b 0;
     H 1 0, H 1 1, H 1 2, b 1;
     H 2 0, H 2 1, H 2 2, b 2;
     a 0, a 1, a 2, c]

/-- Laplace expansion of the border in the sixteen *entries* of the matrix. -/
theorem bordered_det (H : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) (c : R) :
    (bordered H a b c).det = H.det * c - ∑ i, ∑ j, a i * H.adjugate i j * b j := by
  rw [Matrix.det_succ_row_zero]
  simp [bordered, Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.adjugate_fin_three,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

theorem weighted_border (w : Fin 3 → R) (v : Matrix (Fin 3) (Fin 3) R) (a b : Fin 3 → R) :
    (weightedH w v).det * weightedC w a b -
      ∑ i, ∑ j, weightedB w v a i * (weightedH w v).adjugate i j * weightedB w v b j = 0 := by
  let V : Matrix (Fin 3) (Fin 5) R := fun k => ![v k 0, v k 1, v k 2, a k, b k]
  let r : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let c : Fin 4 → Fin 5 := ![0, 1, 2, 4]
  rw [← bordered_det]
  have h : bordered (weightedH w v) (weightedB w v a) (weightedB w v b) (weightedC w a b) =
      (weightedGram w V).submatrix r c := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bordered, weightedH, weightedB, weightedC, Matrix.submatrix_apply,
        weightedGram_apply, V, r, c, mul_comm, mul_left_comm, mul_assoc]
  rw [h, gram_minor]

end Tier1
