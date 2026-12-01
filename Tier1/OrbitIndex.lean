import Tier1.Defs
import Mathlib.Data.List.Sort

/-! # Exhaustive length-five coordinate indexing

The lists used by the rank calculations follow Python's
`combinations_with_replacement` order. A tuple is retained precisely when
no sorted image under an allowed pose is lexicographically smaller. -/

namespace Tier1

/-- All weakly increasing tuples of the requested degree, in lexicographic order. -/
def degreeTuples : ℕ → List (List (Fin 5))
  | 0 => [[]]
  | d + 1 => (List.finRange 5).flatMap fun a =>
      ((degreeTuples d).filter fun tail => tail.all (fun b => decide (a ≤ b))).map (a :: ·)

theorem mem_degreeTuples {d : ℕ} (I : List (Fin 5)) :
    I ∈ degreeTuples d ↔ I.length = d ∧ I.Pairwise (· ≤ ·) := by
  induction d generalizing I with
  | zero => cases I <;> simp [degreeTuples]
  | succ d ih =>
    cases I with
    | nil => simp [degreeTuples]
    | cons j J =>
      simp only [degreeTuples, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, List.all_eq_true, decide_eq_true_eq, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, List.pairwise_cons]
      constructor
      · rintro ⟨a, l, ⟨hl, hle⟩, rfl, rfl⟩
        exact ⟨((ih _).mp hl).1, hle, ((ih _).mp hl).2⟩
      · rintro ⟨hl, hle, hs⟩
        exact ⟨j, J, ⟨(ih _).mpr ⟨hl, hs⟩, hle⟩, rfl, rfl⟩

def indexPoses5 (reflections : Bool) : List (Pose 5) :=
  (List.finRange 5).flatMap fun a => if reflections then [(a,false), (a,true)] else [(a,false)]

/-- The representative of a reordered monomial after one particular group action. -/
def sortedPoseIndices (I : List (Fin 5)) (g : Pose 5) : List (Fin 5) :=
  (I.map (poseIndex g)).insertionSort (· ≤ ·)

def orbitIndices5 (reflections : Bool) (d : ℕ) : List (List (Fin 5)) :=
  (degreeTuples d).filter fun I =>
    (indexPoses5 reflections).all fun g => !(sortedPoseIndices I g).lex I

private def throughDegree (d : ℕ) := (List.range d).map Nat.succ

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem d5Indices_eq_enumeration :
    (List.finRange 35).map d5Indices = (throughDegree 5).flatMap (orbitIndices5 true) := by
  decide

theorem d4Rows_eq_enumeration :
    (List.finRange 19).map d4Rows =
      ((throughDegree 4).flatMap (orbitIndices5 true)).map Row5.dihedral := by
  decide

theorem c4Indices_eq_enumeration :
    (List.finRange 25).map c4Indices = (throughDegree 4).flatMap (orbitIndices5 false) := by
  decide

theorem fold4Rows_eq_enumeration :
    (List.finRange 14).map fold4Rows =
      (throughDegree 4).flatMap (fun d => (List.range (d+1)).map (fun j => Row5.folded (d-j) j)) := by
  decide

private def coversSorted (reflections : Bool) (d : ℕ) (table : List (List (Fin 5))) : Bool :=
  ((throughDegree d).flatMap degreeTuples).all fun I =>
    (indexPoses5 reflections).any fun g => table.contains (sortedPoseIndices I g)

private theorem table_covers {n m : ℕ} {table : Fin n → List (Fin 5)} {reflections : Bool}
    (hc : coversSorted reflections m ((List.finRange n).map table) = true)
    (I : List (Fin 5)) (lo : 1 ≤ I.length) (hi : I.length ≤ m) :
    ∃ g ∈ indexPoses5 reflections, ∃ j, (I.map (poseIndex g)).Perm (table j) := by
  let J := I.insertionSort (· ≤ ·)
  have hJI : J.Perm I := List.perm_insertionSort _ _
  have hJ : J ∈ degreeTuples I.length :=
    (mem_degreeTuples _).mpr ⟨hJI.length_eq, List.pairwise_insertionSort _ _⟩
  have hd : I.length ∈ throughDegree m := by
    simp only [throughDegree, List.mem_map, List.mem_range]
    exact ⟨I.length - 1, by omega, by omega⟩
  obtain ⟨g, hg, h⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp hc J (List.mem_flatMap.mpr ⟨_, hd, hJ⟩))
  obtain ⟨j, _, hj⟩ := List.mem_map.mp (List.contains_iff_mem.mp h)
  refine ⟨g, hg, j, ?_⟩
  rw [hj]
  exact ((hJI.map _).symm.trans (List.perm_insertionSort _ _).symm)

/-- Every ordered tensor entry of degrees one through five has a listed
representative up to one dihedral action and permutation of tensor factors. -/
theorem d5Indices_cover (I : List (Fin 5)) (lo : 1 ≤ I.length) (hi : I.length ≤ 5) :
    ∃ g ∈ indexPoses5 true, ∃ j, (I.map (poseIndex g)).Perm (d5Indices j) :=
  table_covers (by decide) I lo hi

/-- The rotation-only table covers the four orders used by the cyclic control. -/
theorem c4Indices_cover (I : List (Fin 5)) (lo : 1 ≤ I.length) (hi : I.length ≤ 4) :
    ∃ g ∈ indexPoses5 false, ∃ j, (I.map (poseIndex g)).Perm (c4Indices j) :=
  table_covers (by decide) I lo hi

end Tier1
