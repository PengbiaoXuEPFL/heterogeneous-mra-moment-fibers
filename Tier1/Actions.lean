import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel

/-! Finite group views and matching for the complete periodic signal, as in §1.
The two coordinates of a pose are the offset and the reflection bit in the
index formula used by the audit scripts. -/

namespace Tier1

abbrev Signal (L : ℕ) (R : Type*) := Fin L → R
abbrev Pose (L : ℕ) := Fin L × Bool

variable {L : ℕ} [NeZero L] {R : Type*}

/-- Pullback index of a dihedral view, with the offset taken modulo the length. -/
def poseIndex (g : Pose L) (j : Fin L) : Fin L :=
  if g.2 then g.1 - j else g.1 + j

def view (g : Pose L) (x : Signal L R) : Signal L R :=
  fun j => x (poseIndex g j)

/-- Paper convention for a power of the unit cyclic shift. -/
def shiftView (s : Fin L) (x : Signal L R) : Signal L R :=
  fun j => x (j - s)

theorem shiftView_zero (x : Signal L R) : shiftView 0 x = x := by
  funext j
  simp [shiftView]

theorem shiftView_add (r s : Fin L) (x : Signal L R) :
    shiftView (r + s) x = shiftView r (shiftView s x) := by
  funext j
  simp [shiftView, sub_add_eq_sub_sub]

theorem shiftView_eq_view (s : Fin L) (x : Signal L R) :
    shiftView s x = view (-s, false) x := by
  funext j
  simp [shiftView, view, poseIndex, sub_eq_add_neg, add_comm]

/-- Enumerating offset and reflection bit enumerates Mathlib's dihedral group
exactly once, including both elements above a rotation/reflection at small lengths. -/
def poseEquiv (L : ℕ) [NeZero L] : DihedralGroup L ≃ Pose L where
  toFun
    | .r s => ((ZMod.finEquiv L).symm s, false)
    | .sr s => ((ZMod.finEquiv L).symm s, true)
  invFun g := if g.2 then .sr (ZMod.finEquiv L g.1) else .r (ZMod.finEquiv L g.1)
  left_inv := by rintro (s | s) <;> simp
  right_inv := by rintro ⟨s, b⟩; cases b <;> simp

theorem view_one (x : Signal L R) : view (poseEquiv L 1) x = x := by
  funext j
  change x ((ZMod.finEquiv L).symm 0 + j) = x j
  simp

theorem view_mul (g h : DihedralGroup L) (x : Signal L R) :
    view (poseEquiv L (g * h)) x = view (poseEquiv L g) (view (poseEquiv L h) x) := by
  funext j
  cases g <;> cases h <;> simp [poseEquiv, view, poseIndex] <;> congr 1 <;> abel

def OrbitEquivalent (x y : Signal L R) : Prop :=
  ∃ g : Pose L, x = view g y

/-- Each label can be aligned independently. The same permutation also
identifies the two weight vectors. -/
def MixtureOrbitEquivalent {K : ℕ} (x y : Fin K → Signal L R) (w v : Fin K → R) : Prop :=
  ∃ π : Equiv.Perm (Fin K), ∀ k, w k = v (π k) ∧ OrbitEquivalent (x k) (y (π k))

def poseCostSq [Ring R] (g : Pose L) (x y : Signal L R) : R :=
  ∑ j, (x j - view g y j) ^ 2

/-- The squared orbit distance in the original Euclidean coordinates. -/
def orbitDistSq [Ring R] [LinearOrder R] (x y : Signal L R) : R :=
  Finset.univ.inf' ⟨(0, false), Finset.mem_univ _⟩ (fun g => poseCostSq g x y)

/-- Squared optimal RMS matching distance of §1, with independent alignments
and the uniform average over labels. -/
def matchingDistSq {K : ℕ} [NeZero K] [Field R] [LinearOrder R]
    (x y : Fin K → Signal L R) : R :=
  letI : Fintype (Equiv.Perm (Fin K)) := fintypePerm
  Finset.univ.inf' ⟨Equiv.refl (Fin K), Finset.mem_univ _⟩
    (fun π => (∑ k, orbitDistSq (x k) (y (π k))) / (K : R))

end Tier1
