import Tier1.Coordinates

/-! # Recovering the Gram coordinates from the nineteen measured moments
Each column indexes one normalized tensor entry in the dihedral audit order. -/

namespace Tier1

open scoped Matrix

/-- The sixteen base features as linear contractions of measured tensor entries. -/
def baseReadout : Matrix (Fin 16) (Fin 19) ℚ :=
  ![![5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 5, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 5, 30, 30, 30, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 40, 40, 30, 120, 120, 60, 30, 60, 120],
    ![0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 5, 10, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 20, 20, 10, 20, 20, 10, 10, 10, 0],
    ![0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 10, 0, 10, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 10, 30, 20, 20, 0, 5, 30],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]

/-- The three quadratic-product contractions, ordered PP, PQ, QQ. -/
def extraReadout : Matrix (Fin 3) (Fin 19) ℚ :=
  ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 10, 0, 0, 0, 10, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 10, 0, 0, 0, 5, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 10, 0, 0, 10]]

/-- Readout in the order of the independent output variables used for differentiation. -/
def readoutMatrix : Matrix (Fin 16 ⊕ Fin 3) (Fin 19) ℚ :=
  Sum.elim baseReadout extraReadout

def reconstructionMatrix : Matrix (Fin 19) (Fin 16 ⊕ Fin 3) ℚ :=
  fun i => Sum.elim (baseCoeff i) (extraCoeff i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem readout_synthesis : readoutMatrix * reconstructionMatrix = 1 := by
  apply Matrix.ext
  exact (by decide +kernel : ∀ i j, (readoutMatrix * reconstructionMatrix) i j =
    (1 : Matrix (Fin 16 ⊕ Fin 3) (Fin 16 ⊕ Fin 3) ℚ) i j)

/-- Every adapted output coordinate, including all three Gram border
coordinates, is a fixed linear contraction of the actual group averages. -/
theorem adapted_from_raw {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 17 → R) :
    Sum.elim (baseMom θ) (extraMom θ) =
      (readoutMatrix.map (algebraMap ℚ R)) *ᵥ (fun i => modelMoment (d4Rows i) θ) := by
  have h : (fun i => modelMoment (d4Rows i) θ) =
      (reconstructionMatrix.map (algebraMap ℚ R)) *ᵥ Sum.elim (baseMom θ) (extraMom θ) := by
    funext i
    rw [raw_from_adapted]
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, reconstructionMatrix]
  rw [h, Matrix.mulVec_mulVec, ← Matrix.map_mul, readout_synthesis,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

end Tier1
