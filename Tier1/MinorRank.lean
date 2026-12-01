import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Transporting a modular inverse certificate to the measured Jacobian -/

namespace Tier1

variable {n m p : ℕ}

private theorem det_int_cast {K : Type*} [CommRing K] (A : Matrix (Fin n) (Fin n) ℤ) :
    (A.map (Int.cast : ℤ → K)).det = (A.det : K) :=
  ((Int.castRingHom K).map_det A).symm

theorem integer_det_ne_zero (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 101))
    (h : A.map (Int.cast : ℤ → ZMod 101) * B = 1) : A.det ≠ 0 := by
  have hd := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hd
  rw [det_int_cast] at hd
  intro hz
  simp [hz] at hd
  exact (by decide : (0 : ZMod 101) ≠ 1) hd

theorem real_det_ne_zero (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 101))
    (h : A.map (Int.cast : ℤ → ZMod 101) * B = 1) : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
  rw [det_int_cast]
  exact_mod_cast integer_det_ne_zero A B h

/-- Applying row and column selectors cannot increase rank, even if a
selector repeats an index. -/
theorem selected_rank_le {F : Type*} [Field F] (M : Matrix (Fin m) (Fin p) F)
    (r : Fin n → Fin m) (c : Fin n → Fin p) : (M.submatrix r c).rank ≤ M.rank := by
  let L := (1 : Matrix (Fin m) (Fin m) F).submatrix r (Equiv.refl _)
  let C := (1 : Matrix (Fin p) (Fin p) F).submatrix (Equiv.refl _) c
  have h : M.submatrix r c = L * M * C := by
    dsimp only [L, C]
    rw [Matrix.one_submatrix_mul r (Equiv.refl _), Matrix.mul_submatrix_one (Equiv.refl _) c]
    rfl
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem certified_minor_rank {F : Type*} [Field F] [CharZero F] (M : Matrix (Fin m) (Fin p) F)
    (r : Fin n → Fin m) (c : Fin n → Fin p) (A : Matrix (Fin n) (Fin n) ℤ)
    (B : Matrix (Fin n) (Fin n) (ZMod 101))
    (h : A.map (Int.cast : ℤ → ZMod 101) * B = 1)
    (ha : A.map (Int.cast : ℤ → F) = (60 : F) • M.submatrix r c) : n ≤ M.rank := by
  have ha0 : (A.map (Int.cast : ℤ → F)).det ≠ 0 := by
    rw [det_int_cast]
    exact_mod_cast integer_det_ne_zero A B h
  rw [ha, Matrix.det_smul] at ha0
  have hs : (M.submatrix r c).det ≠ 0 := right_ne_zero_of_mul ha0
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hs))
  simpa only [hr, Fintype.card_fin] using selected_rank_le M r c

end Tier1
