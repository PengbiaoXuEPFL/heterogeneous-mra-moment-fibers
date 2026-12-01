import Tier1.OrbitIndex
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # From ordered tensor entries to the measured coordinates -/

namespace Tier1

variable {L : ℕ} {R : Type*}

private theorem tensorMonomial_prod [Monoid R] (x : Signal L R) (I : List (Fin L)) :
    tensorMonomial x I = (I.map x).prod := by
  induction I <;> simp_all [tensorMonomial]

theorem tensorMonomial_perm [CommMonoid R] (x : Signal L R) {I J : List (Fin L)} (h : I.Perm J) :
    tensorMonomial x I = tensorMonomial x J := by
  simpa only [tensorMonomial_prod] using (h.map x).prod_eq

theorem tensorMonomial_poseIndices [NeZero L] [Monoid R] (x : Signal L R)
    (I : List (Fin L)) (g : Pose L) :
    tensorMonomial x (I.map (poseIndex g)) = tensorMonomial (view g x) I := by
  induction I <;> simp_all [tensorMonomial, view]

variable [NeZero L] [CommRing R] [Algebra ℚ R]

theorem dihedralEntry_perm (x : Signal L R) {I J : List (Fin L)} (h : I.Perm J) :
    dihedralEntry x I = dihedralEntry x J := by
  simp only [dihedralEntry, tensorMonomial_perm _ h]

/-- Acting on all tensor indices permutes the terms of the uniform group average. -/
theorem dihedralEntry_poseIndices (x : Signal L R) (I : List (Fin L)) (g : Pose L) :
    dihedralEntry x (I.map (poseIndex g)) = dihedralEntry x I := by
  let e := poseEquiv L
  let left : Pose L ≃ Pose L := e.symm.trans ((Equiv.mulLeft (e.symm g)).trans e)
  have hview (h : Pose L) : view g (view h x) = view (left h) x := by
    change _ = view (poseEquiv L ((e.symm g) * (e.symm h))) x
    rw [view_mul]
    simp [e]
  simp only [dihedralEntry, tensorMonomial_poseIndices, hview]
  exact congrArg (_ * ·) (left.sum_comp (fun h => tensorMonomial (view h x) I))

/-- A single representative works for every signal, with exactly the group-average
normalization on both sides. -/
theorem d4_entry_represented (I : List (Fin 5)) (lo : 1 ≤ I.length) (hi : I.length ≤ 4) :
    ∃ j : Fin 19, ∀ x : Signal 5 R, dihedralEntry x I = rowEntry (d4Rows j) x := by
  obtain ⟨g, _, k, hk⟩ := d5Indices_cover I lo (by omega)
  have hlen : (d5Indices k).length ≤ 4 := by simpa only [← hk.length_eq, List.length_map] using hi
  have hshort : ∀ j : Fin 35, (d5Indices j).length ≤ 4 → j.val < 19 := by decide
  refine ⟨⟨k.val, hshort k hlen⟩, fun x => ?_⟩
  exact (dihedralEntry_poseIndices x I g).symm.trans (dihedralEntry_perm x hk)

/-- An arbitrary finite collection of ordered tensor entries, with any repetitions,
has Jacobian rank bounded by the rank of the nineteen orbit representatives. -/
theorem rank_ordered_d4_le {m : ℕ} {F : Type*} [Field F] [Algebra ℚ F]
    (I : Fin m → List (Fin 5)) (h : ∀ i, 1 ≤ (I i).length ∧ (I i).length ≤ 4)
    (θ : Fin 17 → F) :
    (jacobianAt (fun i => Row5.dihedral (I i)) θ).rank ≤ (jacobianAt d4Rows θ).rank := by
  classical
  choose r hr using fun i => d4_entry_represented (R := ParameterPolynomial) (I i) (h i).1 (h i).2
  have hp (i : Fin m) : momentPolynomial (.dihedral (I i)) = momentPolynomial (d4Rows (r i)) := by
    unfold momentPolynomial modelMoment
    change mixture _ _ (fun x => dihedralEntry x (I i)) = _
    rw [funext (hr i)]
  have hJ : jacobianAt (fun i => Row5.dihedral (I i)) θ =
      (jacobianAt d4Rows θ).submatrix r (Equiv.refl _) := by
    ext i j
    exact congrArg (fun p : ParameterPolynomial => MvPolynomial.aeval θ (MvPolynomial.pderiv j p)) (hp i)
  rw [hJ]
  exact Matrix.rank_submatrix_le r (Equiv.refl _) _

end Tier1
