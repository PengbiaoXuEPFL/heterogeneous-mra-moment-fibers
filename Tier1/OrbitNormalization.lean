import Tier1.TensorSymmetry
import Mathlib.Tactic.FieldSimp

/-! # Normalization of the distinct-monomial coordinates in the rank audit

Sorting preserves the commutative tensor monomial. Taking the finite image
of the sorted tuples removes every repetition, just as in the Python set. -/

namespace Tier1

private def rotationsOf (I : List (Fin 5)) (s : Fin 5) : List (Fin 5) :=
  sortedPoseIndices I (s, false)

def distinctD5Terms (I : List (Fin 5)) : Finset (List (Fin 5)) :=
  Finset.univ.image (sortedPoseIndices I)

def distinctC5Terms (I : List (Fin 5)) : Finset (List (Fin 5)) :=
  Finset.univ.image (rotationsOf I)

private def fiberSize {G T : Type*} [Fintype G] [DecidableEq T] (f : G → T) (v : T) : ℕ :=
  (Finset.univ.filter fun g => f g = v).card

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem d5_fibers : ∀ (i : Fin 35) (g : Pose 5),
    (distinctD5Terms (d5Indices i)).card *
      fiberSize (sortedPoseIndices (d5Indices i)) (sortedPoseIndices (d5Indices i) g) = 10 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem c5_fibers : ∀ (i : Fin 25) (s : Fin 5),
    (distinctC5Terms (c4Indices i)).card *
      fiberSize (rotationsOf (c4Indices i)) (rotationsOf (c4Indices i) s) = 5 := by
  decide +kernel

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem uniform_image_sum {G T : Type*} [Fintype G] [DecidableEq T] (f : G → T)
    (v : T → R) (m : ℕ) (hm : m ≠ 0)
    (h : ∀ g, (Finset.univ.image f).card * fiberSize f (f g) = m) :
    ((Finset.univ.image f).card : R) * (algebraMap ℚ R (1 / m) * ∑ g, v (f g)) =
      ∑ t ∈ Finset.univ.image f, v t := by
  rw [Finset.sum_comp, ← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp ht
  have hc : ((Finset.univ.image f).card : ℚ) * (1 / m) * (fiberSize f (f g) : ℚ) = 1 := by
    have hcast : (m : ℚ) ≠ 0 := by exact_mod_cast hm
    field_simp
    exact_mod_cast h g
  have hc' := congrArg (algebraMap ℚ R) hc
  simp only [map_mul, map_natCast, map_one] at hc'
  change _ * ((fiberSize f (f g)) • v (f g)) = _
  rw [nsmul_eq_mul, ← mul_assoc, hc', one_mul]

omit [Algebra ℚ R] in
private theorem sorted_monomial (x : Signal 5 R) (I : List (Fin 5)) (g : Pose 5) :
    tensorMonomial (view g x) I = tensorMonomial x (sortedPoseIndices I g) := by
  rw [← tensorMonomial_poseIndices]
  exact tensorMonomial_perm x (List.perm_insertionSort _ _).symm

/-- Each dihedral orbit-sum row of the audit equals the corresponding
measured tensor entry multiplied by its own orbit size. -/
theorem d5_orbit_sum_normalization (x : Signal 5 R) (i : Fin 35) :
    ((distinctD5Terms (d5Indices i)).card : R) * dihedralEntry x (d5Indices i) =
      ∑ J ∈ distinctD5Terms (d5Indices i), tensorMonomial x J := by
  simp only [dihedralEntry, sorted_monomial]
  rw [show (2 * (↑(5 : ℕ) : ℚ)) = (↑(10 : ℕ) : ℚ) by norm_num]
  exact uniform_image_sum (sortedPoseIndices (d5Indices i)) (tensorMonomial x) 10
    (by decide) (d5_fibers i)

/-- The cyclic orbit-sum uses all distinct sorted rotations. Negating the
rotation index identifies the audit's additive offset with the physical shift. -/
theorem c5_orbit_sum_normalization (x : Signal 5 R) (i : Fin 25) :
    ((distinctC5Terms (c4Indices i)).card : R) * cyclicEntry x (c4Indices i) =
      ∑ J ∈ distinctC5Terms (c4Indices i), tensorMonomial x J := by
  simp only [cyclicEntry, shiftView_eq_view, sorted_monomial]
  have hr := Equiv.sum_comp (Equiv.neg (Fin 5)) (fun s => tensorMonomial x (rotationsOf (c4Indices i) s))
  change (∑ s : Fin 5, tensorMonomial x (sortedPoseIndices (c4Indices i) (-s,false))) = _ at hr
  rw [hr]
  exact uniform_image_sum (rotationsOf (c4Indices i)) (tensorMonomial x) 5 (by decide) (c5_fibers i)

end Tier1
