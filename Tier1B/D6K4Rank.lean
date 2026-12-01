import Tier1.Jet
import Tier1.MinorRank
import Tier1.Gram
import Tier1.UpperCalculus
import Mathlib.RingTheory.Localization.FractionRing

/-! # Four-component dihedral moments of length six

The raw parameter order is four consecutive signals followed by three free weights.
The orbit sums are the coordinates of the discrete audit. Each differs from the
normalized group average by a fixed positive orbit size.
-/

namespace Tier1B.D6

open MvPolynomial
open scoped BigOperators Matrix

variable {R S : Type*} [CommRing R] [CommRing S]

def signalIndex (k : Fin 4) (t : Fin 6) : Fin 27 := ⟨6*k.val + t.val, by omega⟩
def signal (θ : Fin 27 → R) (k : Fin 4) (t : Fin 6) : R := θ (signalIndex k t)
def weight (θ : Fin 27 → R) : Fin 4 → R := ![θ 24, θ 25, θ 26, 1 - θ 24 - θ 25 - θ 26]

/-- Least sorted representatives of the length-six dihedral index orbits through degree four. -/
def representatives : Fin 28 → List (Fin 6) := ![[0], [0, 0], [0, 1], [0, 2], [0, 3], [0, 0, 0], [0, 0, 1], [0, 0, 2], [0, 0, 3], [0, 1, 2], [0, 1, 3], [0, 2, 4], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 2], [0, 0, 0, 3], [0, 0, 1, 1], [0, 0, 1, 2], [0, 0, 1, 3], [0, 0, 1, 4], [0, 0, 1, 5], [0, 0, 2, 2], [0, 0, 2, 3], [0, 0, 2, 4], [0, 0, 3, 3], [0, 1, 2, 3], [0, 1, 2, 4], [0, 1, 3, 4]]

/-- Each row contains the distinct monomials in one dihedral orbit. -/
def orbitWords : Fin 28 → List (List (Fin 6)) := ![
  [[0], [1], [2], [3], [4], [5]],
  [[0, 0], [1, 1], [2, 2], [3, 3], [4, 4], [5, 5]],
  [[0, 1], [0, 5], [1, 2], [2, 3], [3, 4], [4, 5]],
  [[0, 2], [0, 4], [1, 3], [1, 5], [2, 4], [3, 5]],
  [[0, 3], [1, 4], [2, 5]],
  [[0, 0, 0], [1, 1, 1], [2, 2, 2], [3, 3, 3], [4, 4, 4], [5, 5, 5]],
  [[0, 0, 1], [0, 0, 5], [0, 1, 1], [0, 5, 5], [1, 1, 2], [1, 2, 2], [2, 2, 3], [2, 3, 3], [3, 3, 4], [3, 4, 4], [4, 4, 5], [4, 5, 5]],
  [[0, 0, 2], [0, 0, 4], [0, 2, 2], [0, 4, 4], [1, 1, 3], [1, 1, 5], [1, 3, 3], [1, 5, 5], [2, 2, 4], [2, 4, 4], [3, 3, 5], [3, 5, 5]],
  [[0, 0, 3], [0, 3, 3], [1, 1, 4], [1, 4, 4], [2, 2, 5], [2, 5, 5]],
  [[0, 1, 2], [0, 1, 5], [0, 4, 5], [1, 2, 3], [2, 3, 4], [3, 4, 5]],
  [[0, 1, 3], [0, 1, 4], [0, 2, 3], [0, 2, 5], [0, 3, 4], [0, 3, 5], [1, 2, 4], [1, 2, 5], [1, 3, 4], [1, 4, 5], [2, 3, 5], [2, 4, 5]],
  [[0, 2, 4], [1, 3, 5]],
  [[0, 0, 0, 0], [1, 1, 1, 1], [2, 2, 2, 2], [3, 3, 3, 3], [4, 4, 4, 4], [5, 5, 5, 5]],
  [[0, 0, 0, 1], [0, 0, 0, 5], [0, 1, 1, 1], [0, 5, 5, 5], [1, 1, 1, 2], [1, 2, 2, 2], [2, 2, 2, 3], [2, 3, 3, 3], [3, 3, 3, 4], [3, 4, 4, 4], [4, 4, 4, 5], [4, 5, 5, 5]],
  [[0, 0, 0, 2], [0, 0, 0, 4], [0, 2, 2, 2], [0, 4, 4, 4], [1, 1, 1, 3], [1, 1, 1, 5], [1, 3, 3, 3], [1, 5, 5, 5], [2, 2, 2, 4], [2, 4, 4, 4], [3, 3, 3, 5], [3, 5, 5, 5]],
  [[0, 0, 0, 3], [0, 3, 3, 3], [1, 1, 1, 4], [1, 4, 4, 4], [2, 2, 2, 5], [2, 5, 5, 5]],
  [[0, 0, 1, 1], [0, 0, 5, 5], [1, 1, 2, 2], [2, 2, 3, 3], [3, 3, 4, 4], [4, 4, 5, 5]],
  [[0, 0, 1, 2], [0, 0, 4, 5], [0, 1, 1, 5], [0, 1, 2, 2], [0, 1, 5, 5], [0, 4, 4, 5], [1, 1, 2, 3], [1, 2, 3, 3], [2, 2, 3, 4], [2, 3, 4, 4], [3, 3, 4, 5], [3, 4, 5, 5]],
  [[0, 0, 1, 3], [0, 0, 3, 5], [0, 1, 1, 4], [0, 2, 3, 3], [0, 2, 5, 5], [0, 3, 3, 4], [1, 1, 2, 4], [1, 2, 2, 5], [1, 3, 4, 4], [1, 4, 4, 5], [2, 2, 3, 5], [2, 4, 5, 5]],
  [[0, 0, 1, 4], [0, 0, 2, 5], [0, 1, 1, 3], [0, 2, 2, 3], [0, 3, 4, 4], [0, 3, 5, 5], [1, 1, 2, 5], [1, 2, 2, 4], [1, 3, 3, 4], [1, 4, 5, 5], [2, 3, 3, 5], [2, 4, 4, 5]],
  [[0, 0, 1, 5], [0, 1, 1, 2], [0, 4, 5, 5], [1, 2, 2, 3], [2, 3, 3, 4], [3, 4, 4, 5]],
  [[0, 0, 2, 2], [0, 0, 4, 4], [1, 1, 3, 3], [1, 1, 5, 5], [2, 2, 4, 4], [3, 3, 5, 5]],
  [[0, 0, 2, 3], [0, 0, 3, 4], [0, 1, 3, 3], [0, 1, 4, 4], [0, 2, 2, 5], [0, 3, 3, 5], [1, 1, 3, 4], [1, 1, 4, 5], [1, 2, 4, 4], [1, 2, 5, 5], [2, 2, 4, 5], [2, 3, 5, 5]],
  [[0, 0, 2, 4], [0, 2, 2, 4], [0, 2, 4, 4], [1, 1, 3, 5], [1, 3, 3, 5], [1, 3, 5, 5]],
  [[0, 0, 3, 3], [1, 1, 4, 4], [2, 2, 5, 5]],
  [[0, 1, 2, 3], [0, 1, 2, 5], [0, 1, 4, 5], [0, 3, 4, 5], [1, 2, 3, 4], [2, 3, 4, 5]],
  [[0, 1, 2, 4], [0, 1, 3, 5], [0, 2, 3, 4], [0, 2, 4, 5], [1, 2, 3, 5], [1, 3, 4, 5]],
  [[0, 1, 3, 4], [0, 2, 3, 5], [1, 2, 4, 5]]]

def wordValue (x : Fin 6 → R) (w : List (Fin 6)) : R := (w.map x).prod

def single (i : Fin 28) (x : Fin 6 → R) : R :=
  ((orbitWords i).map (wordValue x)).sum

def moment (θ : Fin 27 → R) (i : Fin 28) : R := ∑ k, weight θ k * single i (signal θ k)

abbrev ParameterPoly := MvPolynomial (Fin 27) ℚ

noncomputable def polys (i : Fin 28) : ParameterPoly := moment X i

noncomputable def jacobianAt [Algebra ℚ R] (θ : Fin 27 → R) : Matrix (Fin 28) (Fin 27) R :=
  fun i j => aeval θ (pderiv j (polys i))

theorem map_single (f : R →+* S) (i : Fin 28) (x : Fin 6 → R) :
    f (single i x) = single i (fun k => f (x k)) := by
  simp only [single, map_list_sum, List.map_map, wordValue, Function.comp_def, map_list_prod]
  rfl

theorem map_moment (f : R →+* S) (θ : Fin 27 → R) (i : Fin 28) :
    f (moment θ i) = moment (fun k => f (θ k)) i := by
  simp only [moment, map_sum, map_mul, map_single]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k <;> simp [weight]

theorem aeval_polys [Algebra ℚ R] (θ : Fin 27 → R) (i : Fin 28) :
    aeval θ (polys i) = moment θ i := by
  simpa [polys] using map_moment (aeval (R := ℚ) θ).toRingHom (X : Fin 27 → ParameterPoly) i

theorem moment_coordinate_hasDerivAt (θ : Fin 27 → ℝ) (i : Fin 28) (j : Fin 27) :
    HasDerivAt (fun t : ℝ => moment (Function.update θ j t) i)
      (jacobianAt θ i j) (θ j) := by
  simpa only [aeval_polys, jacobianAt] using Tier1.polynomial_coordinate_hasDerivAt (polys i) θ j

def integerPoint : Fin 27 → ℤ := ![746, 524, 843, 639, 728, 487, 19, 717, 669, 856, 728, 955, 425, 754, 420, 615, 769, 719, 355, 651, 216, 732, 741, 160, 1, 1, 1]

def witness (i : Fin 27) : ℚ := if i.val < 24 then (integerPoint i : ℚ) else 1/4

theorem positive_witness : (∀ i, 0 < witness i) ∧ (∀ k, 0 < weight witness k) := by
  constructor <;> decide +kernel

def jet (θ : Fin 27 → ℚ) (j k : Fin 27) : DualNumber ℚ := ⟨θ k, if k = j then 1 else 0⟩

private theorem jet_fst (θ : Fin 27 → ℚ) (j : Fin 27) (p : ParameterPoly) :
    (aeval (jet θ j) p).fst = aeval θ p :=
  comp_aeval_apply (jet θ j) (TrivSqZeroExt.fstHom ℚ ℚ ℚ) p

private theorem jet_snd (θ : Fin 27 → ℚ) (j : Fin 27) (p : ParameterPoly) :
    (aeval (jet θ j) p).snd = aeval θ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [jet_fst, jet, hp, mul_comm, add_comm]
    · simp [jet_fst, jet, hp, hi, mul_comm]

theorem jacobian_eq_jet (θ : Fin 27 → ℚ) (i : Fin 28) (j : Fin 27) :
    jacobianAt θ i j = (moment (jet θ j) i).snd := by
  rw [← aeval_polys]
  exact (jet_snd θ j (polys i)).symm

private def castDual : DualNumber ℤ →+* DualNumber ℚ where
  toFun x := ⟨(x.fst : ℚ), (x.snd : ℚ)⟩
  map_one' := by rfl
  map_zero' := by rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def integerJet (j k : Fin 27) : DualNumber ℤ :=
  ⟨integerPoint k, if k = j then (if k.val < 24 then 1 else 4) else 0⟩

def weightJet (j : Fin 27) : Fin 4 → DualNumber ℤ := ![
  integerJet j 24, integerJet j 25, integerJet j 26,
  4 - integerJet j 24 - integerJet j 25 - integerJet j 26]

/-- The integer tangent of the mixture with all four weights multiplied by four. -/
def witnessCleared : Matrix (Fin 28) (Fin 27) ℤ := fun i j =>
  (∑ k, weightJet j k * single i (signal (integerJet j) k)).snd

private theorem cast_signalJet (j : Fin 27) (k : Fin 4) (t : Fin 6) :
    castDual (signal (integerJet j) k t) = signal (jet witness j) k t := by
  have h : (signalIndex k t).val < 24 := by dsimp [signalIndex]; omega
  ext <;> simp [castDual, signal, jet, integerJet, witness, h, apply_ite]

private theorem cast_weightJet (j : Fin 27) (k : Fin 4) :
    castDual (weightJet j k) = 4 * weight (jet witness j) k := by
  fin_cases k <;> fin_cases j <;> apply TrivSqZeroExt.ext <;> decide +kernel

theorem witnessCleared_source :
    witnessCleared.map (Int.cast : ℤ → ℚ) = (4 : ℚ) • jacobianAt witness := by
  ext i j
  change ((∑ k, weightJet j k * single i (signal (integerJet j) k)).snd : ℚ) =
    4 * jacobianAt witness i j
  have he : castDual (∑ k, weightJet j k * single i (signal (integerJet j) k)) =
      4 * moment (jet witness j) i := by
    simp only [map_sum, map_mul, map_single, cast_weightJet, cast_signalJet,
      moment, Finset.mul_sum, mul_assoc]
  have hs := congrArg TrivSqZeroExt.snd he
  rw [jacobian_eq_jet]
  change ((∑ k, weightJet j k * single i (signal (integerJet j) k)).snd : ℚ) =
    (4 : ℚ) * (moment (jet witness j) i).snd + 0 * (moment (jet witness j) i).fst at hs
  simpa only [zero_mul, add_zero] using hs

end Tier1B.D6

namespace Tier1B.D6

open scoped BigOperators
variable {R : Type*} [CommRing R]

def movedWord (w : List (Fin 6)) (g : Tier1.Pose 6) : List (Fin 6) :=
  (w.map (Tier1.poseIndex g)).insertionSort (· ≤ ·)

/-- This finite identity checks the complete twelve-element group, including stabilizers. -/
private theorem orbit_multiplicities (i : Fin 28) :
    (Finset.univ : Finset (Tier1.Pose 6)).val.map (movedWord (representatives i)) =
    (12 / (orbitWords i).length) • ((orbitWords i : List _) : Multiset _) := by
  fin_cases i <;> decide +kernel

private theorem word_tensor (x : Fin 6 → R) (w : List (Fin 6)) :
    wordValue x w = Tier1.tensorMonomial x w := by
  induction w with
  | nil => rfl
  | cons t w ih => simpa [wordValue, Tier1.tensorMonomial] using congrArg (x t * ·) ih

private theorem movedWord_value (x : Fin 6 → R) (w : List (Fin 6)) (g : Tier1.Pose 6) :
    wordValue x (movedWord w g) = Tier1.tensorMonomial (Tier1.view g x) w := by
  rw [← word_tensor]
  change (List.map x ((List.map (Tier1.poseIndex g) w).insertionSort (· ≤ ·))).prod = _
  rw [(List.Perm.map x (List.perm_insertionSort _ _)).prod_eq]
  simp only [wordValue, List.map_map, Function.comp_def]
  rfl

theorem pose_sum (x : Fin 6 → R) (i : Fin 28) :
    ∑ g : Tier1.Pose 6, Tier1.tensorMonomial (Tier1.view g x) (representatives i) =
      (12 / (orbitWords i).length : ℕ) • single i x := by
  have h := congrArg (fun s : Multiset (List (Fin 6)) => (s.map (wordValue x)).sum)
    (orbit_multiplicities i)
  simp only [Multiset.map_map, Multiset.map_nsmul, Multiset.sum_nsmul] at h
  rw [show (fun g : Tier1.Pose 6 => Tier1.tensorMonomial (Tier1.view g x) (representatives i)) =
      wordValue x ∘ movedWord (representatives i) from
      funext (fun g => (movedWord_value x (representatives i) g).symm)]
  exact h

/-- The raw orbit sum is the observed group-averaged tensor coordinate
multiplied by its positive orbit size. -/
theorem single_eq_orbitSize_mul_average [Algebra ℚ R] (i : Fin 28) (x : Fin 6 → R) :
    single i x = ((orbitWords i).length : R) * Tier1.dihedralEntry x (representatives i) := by
  rw [Tier1.dihedralEntry, pose_sum, nsmul_eq_mul]
  have h : ((orbitWords i).length : R) * algebraMap ℚ R (1 / (2 * (6 : ℕ) : ℚ)) *
      (↑(12 / (orbitWords i).length : ℕ) : R) = 1 := by
    have hq : ((orbitWords i).length : ℚ) * (1 / (2 * (6 : ℕ) : ℚ)) *
      (↑(12 / (orbitWords i).length : ℕ) : ℚ) = 1 := by
      fin_cases i <;> decide +kernel
    simpa only [map_mul, map_one, map_natCast] using congrArg (algebraMap ℚ R) hq
  rw [← mul_assoc, ← mul_assoc, h, one_mul]

end Tier1B.D6

namespace Tier1B.D6
/-- Nondecreasing words of fixed length in the six sample indices. -/
private def sortedWords : ℕ → List (List (Fin 6))
  | 0 => [[]]
  | d + 1 => (List.finRange 6).flatMap fun a =>
      ((sortedWords d).filter fun t => t.all fun b => decide (a ≤ b)).map (a :: ·)

private theorem mem_sortedWords {d : ℕ} (I : List (Fin 6)) :
    I ∈ sortedWords d ↔ I.length = d ∧ I.Pairwise (· ≤ ·) := by
  induction d generalizing I with
  | zero => cases I <;> simp [sortedWords]
  | succ d ih =>
    cases I with
    | nil => simp [sortedWords]
    | cons j J =>
      simp only [sortedWords, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
        List.mem_filter, List.all_eq_true, decide_eq_true_eq, List.cons.injEq, List.length_cons,
        Nat.succ.injEq, List.pairwise_cons]
      constructor
      · rintro ⟨a, l, ⟨hl, hle⟩, rfl, rfl⟩
        exact ⟨((ih _).mp hl).1, hle, ((ih _).mp hl).2⟩
      · rintro ⟨hl, hle, hs⟩
        exact ⟨j, J, ⟨(ih _).mpr ⟨hl, hs⟩, hle⟩, rfl, rfl⟩

/-- The listed orbits partition all sorted words through degree four, including repeated indices. -/
theorem quartic_orbit_partition :
    (((List.finRange 28).flatMap orbitWords).Perm ([1, 2, 3, 4].flatMap sortedWords)) ∧
      ((List.finRange 28).flatMap orbitWords).Nodup := by
  decide +kernel

/-- Every raw ordered tensor index is represented by a single monomial in the tables. -/
theorem quartic_word_covered (I : List (Fin 6)) (lo : 1 ≤ I.length) (hi : I.length ≤ 4) :
    ∃ i, ∃ w ∈ orbitWords i, I.Perm w := by
  let J := I.insertionSort (· ≤ ·)
  have hJI : J.Perm I := List.perm_insertionSort _ _
  have hJ : J ∈ sortedWords I.length :=
    (mem_sortedWords _).mpr ⟨hJI.length_eq, List.pairwise_insertionSort _ _⟩
  have hlen : I.length ∈ ([1, 2, 3, 4] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hm := quartic_orbit_partition.1.mem_iff.mpr (List.mem_flatMap.mpr ⟨_, hlen, hJ⟩)
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp hm
  exact ⟨i, J, h, hJI.symm⟩

end Tier1B.D6

namespace Tier1B.D6

open MvPolynomial
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- These coordinates use the uniform Haar probability measure on the twelve poses. -/
def averagedMoment (θ : Fin 27 → R) (i : Fin 28) : R :=
  ∑ k, weight θ k * Tier1.dihedralEntry (signal θ k) (representatives i)

theorem moment_eq_length_mul_averaged (θ : Fin 27 → R) (i : Fin 28) :
    moment θ i = ((orbitWords i).length : R) * averagedMoment θ i := by
  simp only [moment, averagedMoment, single_eq_orbitSize_mul_average, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

noncomputable def averagedPolys (i : Fin 28) : ParameterPoly := averagedMoment X i

noncomputable def averageJacobianAt (θ : Fin 27 → R) : Matrix (Fin 28) (Fin 27) R :=
  fun i j => aeval θ (pderiv j (averagedPolys i))

private theorem polys_eq_scale (i : Fin 28) :
    polys i = C ((orbitWords i).length : ℚ) * averagedPolys i := by
  simpa [polys, averagedPolys] using moment_eq_length_mul_averaged (R := ParameterPoly) X i

theorem aeval_averagedPolys {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F) (i : Fin 28) :
    aeval θ (averagedPolys i) = averagedMoment θ i := by
  have h := congrArg (aeval θ) (polys_eq_scale i)
  rw [aeval_polys, moment_eq_length_mul_averaged] at h
  simp only [map_mul, map_natCast] at h
  have hq : ((orbitWords i).length : ℚ) ≠ 0 := by fin_cases i <;> decide +kernel
  have hF := ((map_ne_zero (algebraMap ℚ F)).mpr hq)
  have hs : ((orbitWords i).length : F) ≠ 0 := by simpa using hF
  exact (mul_left_cancel₀ hs h).symm

theorem averagedMoment_coordinate_hasDerivAt (θ : Fin 27 → ℝ) (i : Fin 28) (j : Fin 27) :
    HasDerivAt (fun t : ℝ => averagedMoment (Function.update θ j t) i)
      (averageJacobianAt θ i j) (θ j) := by
  simpa only [aeval_averagedPolys, averageJacobianAt] using
    Tier1.polynomial_coordinate_hasDerivAt (averagedPolys i) θ j

theorem averageJacobianAt_rank {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F) :
    (averageJacobianAt θ).rank = (jacobianAt θ).rank := by
  let D : Matrix (Fin 28) (Fin 28) F := Matrix.diagonal (fun i => ((orbitWords i).length : F))
  have h : jacobianAt θ = D * averageJacobianAt θ := by
    ext i j
    change aeval θ (pderiv j (polys i)) = _
    rw [polys_eq_scale, pderiv_C_mul, map_mul, aeval_C, map_natCast]
    simp only [D, Matrix.diagonal_mul, averageJacobianAt]
  have hD : IsUnit D.det := by
    rw [isUnit_iff_ne_zero, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    have hq : ((orbitWords i).length : ℚ) ≠ 0 := by fin_cases i <;> decide +kernel
    simpa using ((map_ne_zero (algebraMap ℚ F)).mpr hq)
  rw [h, Matrix.rank_mul_eq_right_of_isUnit_det D _ hD]

end Tier1B.D6


namespace Tier1B.D6
open Matrix
open scoped BigOperators Matrix

/-- The six features are 1, the signal sum, its square, and the lag 0, 1 and 2 correlations. -/
def feature {R : Type*} [CommRing R] (x : Fin 6 → R) : Fin 6 → R :=
  let s := x 0 + x 1 + x 2 + x 3 + x 4 + x 5
  ![1, s, s^2, x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3 + x 4 * x 4 + x 5 * x 5, x 0 * x 1 + x 1 * x 2 + x 2 * x 3 + x 3 * x 4 + x 4 * x 5 + x 0 * x 5, x 0 * x 2 + x 1 * x 3 + x 2 * x 4 + x 3 * x 5 + x 0 * x 4 + x 1 * x 5]

/-- Linear readout in the 28 orbit sums, with normalized constant moment one. -/
def gramRead {R : Type*} [CommRing R] (y : Fin 28 → R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, y 0, y 1 + 2 * y 2 + 2 * y 3 + 2 * y 4, y 1, y 2, y 3;
     y 0, y 1 + 2 * y 2 + 2 * y 3 + 2 * y 4, y 5 + 3 * y 6 + 3 * y 7 + 3 * y 8 + 6 * y 9 + 6 * y 10 + 6 * y 11, y 5 + y 6 + y 7 + y 8, y 6 + 2 * y 9 + y 10, y 7 + y 9 + y 10 + 3 * y 11;
     y 1 + 2 * y 2 + 2 * y 3 + 2 * y 4, y 5 + 3 * y 6 + 3 * y 7 + 3 * y 8 + 6 * y 9 + 6 * y 10 + 6 * y 11, y 12 + 4 * y 13 + 4 * y 14 + 4 * y 15 + 6 * y 16 + 12 * y 17 + 12 * y 18 + 12 * y 19 + 12 * y 20 + 6 * y 21 + 12 * y 22 + 12 * y 23 + 6 * y 24 + 24 * y 25 + 24 * y 26 + 24 * y 27, y 12 + 2 * y 13 + 2 * y 14 + 2 * y 15 + 2 * y 16 + 2 * y 17 + 2 * y 18 + 2 * y 19 + 2 * y 20 + 2 * y 21 + 2 * y 22 + 2 * y 23 + 2 * y 24, y 13 + 2 * y 16 + 3 * y 17 + 2 * y 18 + 2 * y 19 + 4 * y 20 + y 22 + 6 * y 25 + 4 * y 26 + 4 * y 27, y 14 + 2 * y 17 + y 18 + 2 * y 19 + y 20 + 2 * y 21 + 2 * y 22 + 5 * y 23 + 4 * y 25 + 6 * y 26 + 4 * y 27;
     y 1, y 5 + y 6 + y 7 + y 8, y 12 + 2 * y 13 + 2 * y 14 + 2 * y 15 + 2 * y 16 + 2 * y 17 + 2 * y 18 + 2 * y 19 + 2 * y 20 + 2 * y 21 + 2 * y 22 + 2 * y 23 + 2 * y 24, y 12 + 2 * y 16 + 2 * y 21 + 2 * y 24, y 13 + y 17 + y 22, y 14 + y 18 + y 20 + y 23;
     y 2, y 6 + 2 * y 9 + y 10, y 13 + 2 * y 16 + 3 * y 17 + 2 * y 18 + 2 * y 19 + 4 * y 20 + y 22 + 6 * y 25 + 4 * y 26 + 4 * y 27, y 13 + y 17 + y 22, y 16 + 2 * y 20 + 2 * y 25 + 2 * y 27, y 17 + y 19 + 2 * y 26;
     y 3, y 7 + y 9 + y 10 + 3 * y 11, y 14 + 2 * y 17 + y 18 + 2 * y 19 + y 20 + 2 * y 21 + 2 * y 22 + 5 * y 23 + 4 * y 25 + 6 * y 26 + 4 * y 27, y 14 + y 18 + y 20 + y 23, y 17 + y 19 + 2 * y 26, y 21 + 2 * y 23 + 2 * y 25 + 2 * y 27]

theorem map_gramRead {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (y : Fin 28 → R) : (gramRead y).map f = gramRead (fun i => f (y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gramRead, map_ofNat]

end Tier1B.D6


namespace Tier1B.D6
open Matrix
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 14000000 in
theorem gramRead_single (x : Fin 6 → R) (i j : Fin 6) :
    gramRead (fun k => single k x) i j = feature x i * feature x j := by
  fin_cases i <;> fin_cases j <;>
    simp [gramRead, feature, single, orbitWords, wordValue, Matrix.cons_val] <;> ring

def features (θ : Fin 27 → R) : Matrix (Fin 4) (Fin 6) R :=
  fun k => feature (signal θ k)

set_option maxHeartbeats 2500000 in
/-- Affine linearity also covers the top left entry using the weight normalization. -/
private theorem gramRead_average (w : Fin 4 → R) (h : ∑ k, w k = 1)
    (y : Fin 4 → Fin 28 → R) (i j : Fin 6) :
    gramRead (fun r => ∑ k, w k * y k r) i j = ∑ k, w k * gramRead (y k) i j := by
  simp [Fin.sum_univ_succ, ← add_assoc] at h
  simp only [Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;> simp [gramRead, Matrix.cons_val, ← add_assoc] <;> first | exact h.symm | ring

/-- Adding the fourth atom to the three-atom Gram matrix of Tier 1 is a rank-one update. -/
theorem gramRead_three_add (θ : Fin 27 → R) :
    gramRead (moment θ) =
      Tier1.weightedGram (fun k : Fin 3 => weight θ k.succ)
        (fun (k : Fin 3) i => features θ k.succ i) +
        Matrix.vecMulVec (fun i => weight θ 0 * features θ 0 i) (features θ 0) := by
  ext i j
  have hw : ∑ k, weight θ k = 1 := by simp [Fin.sum_univ_succ, weight]
  rw [show moment θ = fun r => ∑ k, weight θ k * single r (signal θ k) from rfl,
    gramRead_average _ hw (fun k r => single r (signal θ k))]
  simp only [gramRead_single, Matrix.add_apply, Tier1.weightedGram_apply, Tier1.weightedC,
    Matrix.vecMulVec_apply, features]
  rw [Fin.sum_univ_succ]
  simp only [mul_assoc]
  exact add_comm _ _

theorem gramRead_model (θ : Fin 27 → R) :
    gramRead (moment θ) = (features θ)ᵀ * Matrix.diagonal (weight θ) * features θ := by
  rw [gramRead_three_add]
  ext i j
  change _ = ∑ k, ((features θ)ᵀ * Matrix.diagonal (weight θ)) i k * features θ k j
  simp only [Matrix.add_apply, Tier1.weightedGram_apply, Tier1.weightedC, Matrix.vecMulVec_apply,
    Matrix.mul_diagonal, Matrix.transpose_apply]
  rw [Fin.sum_univ_succ (fun k => features θ k i * weight θ k * features θ k j)]
  simp only [mul_comm (features θ _ i) (weight θ _)]
  exact add_comm _ _

theorem gram_rank_le_four {F : Type*} [Field F] (θ : Fin 27 → F) :
    (gramRead (moment θ)).rank ≤ 4 := by
  rw [gramRead_model]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

end Tier1B.D6

namespace Tier1B.D6
open MvPolynomial Matrix
open scoped BigOperators Matrix

/-- The row and column selections in the degree-four `D,6,4` audit. -/
def minorRow : Fin 25 → Fin 28 := ![0, 1, 2, 3, 5, 6, 4, 7, 8, 9, 10, 12, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

def minorCol : Fin 25 → Fin 27 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]

/-- Obtained by selecting rows and columns of the denominator-cleared derivative. -/
def witnessMinor : Matrix (Fin 25) (Fin 25) ℤ := witnessCleared.submatrix minorRow minorCol

private def residues : Matrix (Fin 25) (Fin 25) (ZMod 101) :=
  ![![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4],
    ![78, 38, 70, 66, 42, 65, 38, 20, 25, 96, 42, 92, 42, 94, 32, 18, 23, 24, 3, 90, 28, 50, 68, 17, 3],
    ![1, 74, 52, 56, 15, 60, 56, 82, 58, 84, 94, 40, 59, 37, 56, 78, 21, 83, 3, 66, 70, 48, 84, 86, 0],
    ![56, 15, 60, 1, 74, 52, 84, 94, 40, 56, 82, 58, 78, 21, 83, 59, 37, 56, 48, 84, 86, 3, 66, 70, 55],
    ![18, 73, 39, 35, 10, 63, 73, 98, 90, 44, 10, 86, 10, 62, 61, 41, 18, 28, 32, 15, 83, 57, 34, 40, 54],
    ![56, 3, 40, 9, 23, 4, 1, 11, 16, 51, 86, 38, 84, 34, 42, 50, 1, 15, 61, 53, 65, 15, 21, 70, 48],
    ![33, 21, 83, 39, 19, 35, 48, 21, 46, 19, 10, 63, 9, 62, 12, 21, 47, 16, 25, 34, 59, 52, 45, 14, 3],
    ![75, 64, 1, 44, 97, 83, 27, 38, 85, 17, 98, 64, 3, 78, 73, 82, 33, 99, 82, 51, 6, 0, 15, 2, 82],
    ![27, 27, 74, 55, 48, 66, 88, 53, 34, 64, 15, 69, 55, 77, 23, 11, 58, 34, 94, 75, 83, 52, 35, 30, 46],
    ![46, 0, 41, 12, 61, 31, 36, 45, 62, 91, 46, 82, 40, 25, 49, 64, 100, 19, 39, 5, 73, 82, 45, 9, 23],
    ![34, 1, 74, 73, 25, 51, 31, 32, 75, 11, 15, 24, 97, 38, 24, 24, 77, 75, 96, 55, 15, 59, 89, 65, 17],
    ![27, 65, 2, 25, 78, 3, 65, 61, 86, 89, 78, 90, 78, 81, 22, 88, 74, 44, 64, 92, 68, 82, 60, 83, 86],
    ![28, 12, 11, 62, 52, 21, 10, 87, 96, 56, 86, 76, 83, 7, 90, 59, 33, 19, 72, 61, 51, 29, 21, 14, 29],
    ![35, 31, 81, 61, 56, 44, 10, 19, 56, 0, 0, 67, 91, 97, 100, 91, 7, 39, 64, 13, 46, 41, 44, 37, 46],
    ![18, 92, 18, 52, 15, 16, 12, 91, 25, 2, 75, 26, 97, 22, 51, 1, 85, 70, 53, 64, 99, 38, 55, 66, 76],
    ![70, 88, 31, 84, 80, 34, 67, 7, 72, 19, 90, 36, 11, 75, 36, 22, 33, 100, 63, 20, 95, 51, 38, 72, 36],
    ![1, 15, 96, 68, 59, 68, 75, 43, 5, 69, 2, 54, 48, 70, 55, 70, 24, 22, 55, 16, 66, 31, 44, 71, 29],
    ![11, 2, 90, 54, 34, 23, 35, 92, 51, 65, 60, 13, 41, 42, 80, 5, 85, 11, 78, 30, 96, 69, 4, 33, 90],
    ![63, 82, 33, 88, 80, 10, 20, 66, 64, 48, 39, 91, 20, 98, 11, 75, 66, 60, 46, 84, 44, 51, 52, 86, 22],
    ![76, 94, 44, 87, 60, 43, 34, 77, 89, 62, 70, 81, 63, 58, 32, 26, 82, 94, 51, 92, 43, 19, 86, 72, 60],
    ![35, 75, 38, 15, 48, 30, 41, 71, 68, 33, 39, 78, 88, 93, 4, 64, 37, 14, 38, 80, 86, 26, 91, 48, 9],
    ![62, 63, 81, 63, 91, 17, 21, 25, 52, 30, 60, 79, 96, 41, 63, 35, 73, 16, 16, 82, 10, 75, 48, 4, 12],
    ![60, 41, 22, 15, 94, 58, 79, 24, 81, 24, 29, 50, 45, 62, 50, 22, 2, 15, 76, 66, 59, 50, 57, 31, 23],
    ![15, 30, 16, 13, 73, 33, 8, 20, 79, 28, 59, 88, 62, 98, 48, 99, 61, 5, 36, 9, 57, 22, 87, 6, 85],
    ![1, 93, 56, 93, 12, 37, 86, 33, 77, 13, 59, 33, 69, 59, 63, 60, 4, 84, 57, 10, 3, 62, 37, 100, 14]]

/-- Right inverse over the residue field. -/
def minorInverse : Matrix (Fin 25) (Fin 25) (ZMod 101) :=
  ![![52, 2, 99, 42, 28, 15, 44, 57, 97, 71, 32, 19, 86, 60, 100, 59, 10, 38, 26, 6, 34, 94, 84, 13, 93],
    ![3, 16, 81, 74, 72, 31, 26, 51, 35, 16, 69, 50, 80, 29, 38, 8, 43, 74, 90, 35, 75, 6, 67, 99, 48],
    ![56, 7, 16, 4, 86, 2, 66, 33, 84, 91, 23, 21, 86, 76, 91, 81, 94, 100, 72, 37, 90, 49, 5, 26, 70],
    ![84, 10, 92, 59, 79, 90, 67, 43, 12, 25, 16, 97, 77, 34, 27, 20, 44, 9, 54, 56, 64, 97, 79, 71, 88],
    ![87, 70, 66, 59, 93, 0, 16, 83, 15, 46, 6, 13, 28, 22, 96, 40, 95, 49, 62, 56, 68, 13, 75, 69, 17],
    ![34, 11, 58, 84, 94, 5, 5, 58, 53, 70, 59, 100, 54, 70, 86, 0, 76, 19, 58, 74, 84, 71, 100, 4, 22],
    ![43, 43, 41, 80, 59, 6, 44, 80, 99, 82, 25, 77, 95, 15, 0, 54, 16, 17, 100, 62, 65, 26, 41, 1, 18],
    ![40, 18, 91, 8, 16, 58, 36, 25, 68, 64, 15, 59, 90, 70, 90, 27, 9, 78, 42, 7, 57, 94, 91, 45, 68],
    ![69, 15, 88, 96, 32, 68, 41, 41, 76, 68, 87, 12, 26, 22, 30, 0, 15, 41, 99, 26, 33, 17, 30, 18, 13],
    ![28, 65, 44, 97, 11, 79, 4, 59, 25, 57, 45, 42, 65, 72, 31, 6, 70, 29, 92, 44, 78, 21, 11, 56, 64],
    ![26, 42, 9, 100, 1, 74, 13, 92, 29, 0, 5, 18, 1, 14, 39, 88, 97, 95, 40, 7, 51, 91, 50, 18, 25],
    ![36, 41, 70, 64, 61, 71, 1, 70, 8, 68, 45, 26, 44, 84, 34, 82, 99, 13, 76, 68, 48, 7, 70, 69, 12],
    ![70, 50, 86, 68, 0, 31, 91, 6, 58, 47, 41, 75, 37, 17, 30, 64, 39, 43, 33, 30, 62, 30, 46, 59, 94],
    ![60, 6, 42, 69, 90, 74, 42, 86, 88, 61, 9, 8, 95, 6, 48, 73, 73, 71, 56, 27, 15, 11, 84, 13, 93],
    ![100, 13, 29, 8, 21, 71, 94, 79, 51, 76, 71, 21, 19, 87, 17, 0, 77, 17, 27, 95, 19, 2, 38, 5, 49],
    ![40, 21, 2, 43, 65, 16, 18, 76, 63, 59, 25, 15, 93, 58, 19, 95, 33, 53, 52, 61, 87, 69, 91, 11, 88],
    ![51, 92, 33, 37, 35, 9, 2, 92, 53, 30, 40, 64, 72, 29, 35, 21, 19, 88, 99, 82, 54, 28, 10, 88, 6],
    ![13, 50, 81, 95, 24, 32, 74, 40, 70, 76, 82, 61, 84, 77, 87, 31, 25, 47, 16, 49, 57, 10, 44, 51, 87],
    ![96, 83, 74, 35, 19, 16, 44, 91, 94, 26, 89, 60, 44, 27, 86, 79, 29, 92, 41, 69, 92, 48, 56, 25, 88],
    ![25, 69, 43, 83, 65, 82, 86, 7, 93, 50, 44, 80, 58, 57, 68, 61, 46, 65, 13, 53, 39, 62, 83, 13, 28],
    ![4, 90, 8, 93, 64, 23, 2, 18, 57, 75, 25, 83, 22, 37, 39, 74, 23, 51, 18, 17, 64, 57, 16, 77, 57],
    ![89, 76, 98, 74, 95, 49, 55, 60, 37, 66, 60, 83, 88, 66, 20, 41, 27, 90, 75, 95, 75, 12, 22, 31, 86],
    ![9, 75, 19, 43, 50, 52, 35, 21, 73, 89, 57, 56, 15, 80, 58, 28, 51, 11, 6, 6, 83, 57, 49, 75, 40],
    ![28, 32, 98, 62, 54, 24, 80, 70, 53, 16, 72, 15, 76, 72, 78, 27, 30, 37, 78, 15, 84, 23, 91, 44, 19],
    ![68, 79, 62, 60, 50, 8, 6, 19, 31, 97, 93, 90, 20, 33, 67, 13, 18, 72, 98, 59, 85, 29, 96, 83, 10]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem minor_residues (i : Fin 25) :
    ∀ j, (witnessMinor i j : ZMod 101) = residues i j := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_0 : ∀ j : Fin 25,
    (residues * minorInverse) 0 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 0 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_1 : ∀ j : Fin 25,
    (residues * minorInverse) 1 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 1 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_2 : ∀ j : Fin 25,
    (residues * minorInverse) 2 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 2 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_3 : ∀ j : Fin 25,
    (residues * minorInverse) 3 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 3 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_4 : ∀ j : Fin 25,
    (residues * minorInverse) 4 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 4 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_5 : ∀ j : Fin 25,
    (residues * minorInverse) 5 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 5 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_6 : ∀ j : Fin 25,
    (residues * minorInverse) 6 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 6 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_7 : ∀ j : Fin 25,
    (residues * minorInverse) 7 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 7 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_8 : ∀ j : Fin 25,
    (residues * minorInverse) 8 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 8 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_9 : ∀ j : Fin 25,
    (residues * minorInverse) 9 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 9 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_10 : ∀ j : Fin 25,
    (residues * minorInverse) 10 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 10 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_11 : ∀ j : Fin 25,
    (residues * minorInverse) 11 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 11 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_12 : ∀ j : Fin 25,
    (residues * minorInverse) 12 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 12 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_13 : ∀ j : Fin 25,
    (residues * minorInverse) 13 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 13 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_14 : ∀ j : Fin 25,
    (residues * minorInverse) 14 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 14 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_15 : ∀ j : Fin 25,
    (residues * minorInverse) 15 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 15 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_16 : ∀ j : Fin 25,
    (residues * minorInverse) 16 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 16 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_17 : ∀ j : Fin 25,
    (residues * minorInverse) 17 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 17 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_18 : ∀ j : Fin 25,
    (residues * minorInverse) 18 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 18 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_19 : ∀ j : Fin 25,
    (residues * minorInverse) 19 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 19 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_20 : ∀ j : Fin 25,
    (residues * minorInverse) 20 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 20 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_21 : ∀ j : Fin 25,
    (residues * minorInverse) 21 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 21 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_22 : ∀ j : Fin 25,
    (residues * minorInverse) 22 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 22 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_23 : ∀ j : Fin 25,
    (residues * minorInverse) 23 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 23 j := by
  decide +kernel

set_option maxRecDepth 65536 in
private theorem inverse_row_24 : ∀ j : Fin 25,
    (residues * minorInverse) 24 j = (1 : Matrix (Fin 25) (Fin 25) (ZMod 101)) 24 j := by
  decide +kernel

/-- The 25 row proofs above check the product in the kernel. -/
theorem witnessMinor_inverse : witnessMinor.map (Int.cast : ℤ → ZMod 101) * minorInverse = 1 := by
  have he : witnessMinor.map (Int.cast : ℤ → ZMod 101) = residues :=
    Matrix.ext (fun i j => minor_residues i j)
  rw [he]
  apply Matrix.ext
  intro i j
  fin_cases i
  · exact inverse_row_0 j
  · exact inverse_row_1 j
  · exact inverse_row_2 j
  · exact inverse_row_3 j
  · exact inverse_row_4 j
  · exact inverse_row_5 j
  · exact inverse_row_6 j
  · exact inverse_row_7 j
  · exact inverse_row_8 j
  · exact inverse_row_9 j
  · exact inverse_row_10 j
  · exact inverse_row_11 j
  · exact inverse_row_12 j
  · exact inverse_row_13 j
  · exact inverse_row_14 j
  · exact inverse_row_15 j
  · exact inverse_row_16 j
  · exact inverse_row_17 j
  · exact inverse_row_18 j
  · exact inverse_row_19 j
  · exact inverse_row_20 j
  · exact inverse_row_21 j
  · exact inverse_row_22 j
  · exact inverse_row_23 j
  · exact inverse_row_24 j

/-- Nonvanishing of the selected integer determinant by ring-homomorphism transport. -/
theorem witnessMinor_det_ne_zero : witnessMinor.det ≠ 0 :=
  Tier1.integer_det_ne_zero witnessMinor minorInverse witnessMinor_inverse

/-- Transport the modular certificate to the Jacobian in characteristic zero. -/
theorem rank_ge_25_of_alignment {F : Type*} [Field F] [CharZero F]
    (J : Matrix (Fin 28) (Fin 27) F)
    (h : witnessCleared.map (Int.cast : ℤ → F) = (4 : F) • J) : 25 ≤ J.rank := by
  have he : witnessMinor.map (Int.cast : ℤ → F) = (4 : F) • J.submatrix minorRow minorCol :=
    Matrix.ext (fun i j => congrFun (congrFun h (minorRow i)) (minorCol j))
  have hd : (witnessMinor.map (Int.cast : ℤ → F)).det ≠ 0 := by
    rw [show (witnessMinor.map (Int.cast : ℤ → F)).det = (witnessMinor.det : F) from
      ((Int.castRingHom F).map_det witnessMinor).symm]
    exact_mod_cast witnessMinor_det_ne_zero
  rw [he, Matrix.det_smul] at hd
  have hm : (J.submatrix minorRow minorCol).det ≠ 0 := right_ne_zero_of_mul hd
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hm))
  simpa only [hr, Fintype.card_fin] using Tier1.selected_rank_le J minorRow minorCol

/-- The polynomial Jacobian before evaluating any parameter. -/
noncomputable def formalJacobian : Matrix (Fin 28) (Fin 27) ParameterPoly :=
  fun i j => pderiv j (polys i)

/-- The generic point has 27 algebraically independent parameters. -/
noncomputable def genericJacobian : Matrix (Fin 28) (Fin 27) (FractionRing ParameterPoly) :=
  formalJacobian.map (algebraMap ParameterPoly (FractionRing ParameterPoly))

noncomputable def minorPolynomial : ParameterPoly :=
  (formalJacobian.submatrix minorRow minorCol).det

theorem eval_minorPolynomial {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F) :
    aeval θ minorPolynomial = ((jacobianAt θ).submatrix minorRow minorCol).det :=
  (aeval θ).map_det _

theorem witness_minor_ne_zero : aeval witness minorPolynomial ≠ 0 := by
  have h : (witnessMinor.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [show (witnessMinor.map (Int.cast : ℤ → ℚ)).det = (witnessMinor.det : ℚ) from
      ((Int.castRingHom ℚ).map_det witnessMinor).symm]
    exact_mod_cast witnessMinor_det_ne_zero
  have he : witnessMinor.map (Int.cast : ℤ → ℚ) =
      (4 : ℚ) • (jacobianAt witness).submatrix minorRow minorCol :=
    Matrix.ext (fun i j => congrFun (congrFun witnessCleared_source (minorRow i)) (minorCol j))
  rw [he, Matrix.det_smul] at h
  rw [eval_minorPolynomial]
  exact right_ne_zero_of_mul h

private theorem rank_ge_of_selected_det {F : Type*} [Field F] (J : Matrix (Fin 28) (Fin 27) F)
    (hd : (J.submatrix minorRow minorCol).det ≠ 0) : 25 ≤ J.rank := by
  have hf := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  simpa only [hf, Fintype.card_fin] using Tier1.selected_rank_le J minorRow minorCol

/-- The same lower bound on the nonempty principal open set defined by the minor. -/
theorem rank_ge_25_on_locus {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F)
    (h : aeval θ minorPolynomial ≠ 0) : 25 ≤ (jacobianAt θ).rank :=
  rank_ge_of_selected_det _ (eval_minorPolynomial θ ▸ h)

theorem real_witness_minor_ne_zero : aeval (fun j => (witness j : ℝ)) minorPolynomial ≠ 0 := by
  have he : (Algebra.ofId ℚ ℝ) (aeval witness minorPolynomial) =
      aeval (fun j => (witness j : ℝ)) minorPolynomial :=
    comp_aeval_apply witness (Algebra.ofId ℚ ℝ) minorPolynomial
  rw [← he]
  exact (map_ne_zero (Algebra.ofId ℚ ℝ)).mpr witness_minor_ne_zero

theorem real_witness_rank_ge_25 : 25 ≤ (jacobianAt (fun j => (witness j : ℝ))).rank :=
  rank_ge_25_on_locus _ real_witness_minor_ne_zero

/-- The certified minor stays nonzero in the rational function field. -/
theorem generic_rank_ge_25 : 25 ≤ genericJacobian.rank := by
  have hp : minorPolynomial ≠ 0 := by
    intro h
    exact witness_minor_ne_zero (h ▸ map_zero _)
  apply rank_ge_of_selected_det
  let φ := algebraMap ParameterPoly (FractionRing ParameterPoly)
  change (φ.mapMatrix (formalJacobian.submatrix minorRow minorCol)).det ≠ 0
  rw [← φ.map_det]
  change φ minorPolynomial ≠ 0
  simpa only [map_zero] using (IsFractionRing.injective ParameterPoly (FractionRing ParameterPoly)).ne hp

end Tier1B.D6

namespace Tier1B.D6
open Matrix MvPolynomial
open scoped Matrix BigOperators

private def detSmall {R : Type*} [CommRing R] :
    (n : ℕ) → Matrix (Fin n) (Fin n) R → R
  | 0, _ => 1
  | n+1, m => (List.ofFn (fun j : Fin (n+1) =>
      (-1)^j.val * m 0 j * detSmall n (m.submatrix Fin.succ j.succAbove))).sum

private theorem detSmall_eq {R : Type*} [CommRing R] (n : ℕ) (m : Matrix (Fin n) (Fin n) R) :
    detSmall n m = m.det := by
  induction n with
  | zero => simp [detSmall]
  | succ n ih => rw [detSmall, Matrix.det_succ_row_zero, List.sum_ofFn]; simp_rw [ih]

private def outputJet (q : Fin 28 → ℚ) (j k : Fin 28) : DualNumber ℚ :=
  ⟨q k, if k = j then 1 else 0⟩

private theorem outputJet_snd (q : Fin 28 → ℚ) (j : Fin 28) (f : MvPolynomial (Fin 28) ℚ) :
    (aeval (outputJet q j) f).snd = aeval q (pderiv j f) := by
  have hf (p : MvPolynomial (Fin 28) ℚ) : (aeval (outputJet q j) p).fst = aeval q p :=
    comp_aeval_apply (outputJet q j) (TrivSqZeroExt.fstHom ℚ ℚ ℚ) p
  induction f using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p t hp ht => simp [hp, ht]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i; simp [hf, outputJet, hp, mul_comm, add_comm]
    · simp [hf, outputJet, hp, hi, mul_comm]

private theorem fiveThroughFour {R : Type*} [CommRing R]
    (A : Matrix (Fin 5) (Fin 4) R) (B : Matrix (Fin 4) (Fin 5) R) : (A * B).det = 0 := by
  let A' : Matrix (Fin 5) (Fin 5) R := fun i => Fin.cons 0 (A i)
  let B' : Matrix (Fin 5) (Fin 5) R := Fin.cons 0 B
  have hp : A * B = A' * B' := by
    ext i j
    simp [Matrix.mul_apply, Fin.sum_univ_succ, A', B']
  rw [hp, Matrix.det_mul, Matrix.det_eq_zero_of_column_eq_zero 0 (fun _ => rfl), zero_mul]

private theorem gram_minor_four {R : Type*} [CommRing R] (w : Fin 4 → R)
    (V : Matrix (Fin 4) (Fin 6) R) (r c : Fin 5 → Fin 6) :
    ((Vᵀ * Matrix.diagonal w * V).submatrix r c).det = 0 :=
  fiveThroughFour ((Vᵀ * Matrix.diagonal w).submatrix r id) (V.submatrix id c)

private def borderLeft (i : Fin 3) : Fin 5 → Fin 6 := ![0,1,2,3,if i = 2 then 5 else 4]
private def borderRight (i : Fin 3) : Fin 5 → Fin 6 := ![0,1,2,3,if i = 0 then 4 else 5]
private def minorCols : Fin 3 → Fin 28 := ![16,19,21]


/-- The three lower right Schur borders, written without inversion. -/
noncomputable def gramEquation (i : Fin 3) : MvPolynomial (Fin 28) ℚ :=
  ((gramRead (X : Fin 28 → MvPolynomial (Fin 28) ℚ)).submatrix (borderLeft i) (borderRight i)).det

private theorem eval_gramEquation {R : Type*} [CommRing R] [Algebra ℚ R] (i : Fin 3)
    (y : Fin 28 → R) : aeval y (gramEquation i) =
    ((gramRead y).submatrix (borderLeft i) (borderRight i)).det := by
  rw [gramEquation, AlgHom.map_det]
  apply congrArg Matrix.det
  change ((gramRead (X : Fin 28 → MvPolynomial (Fin 28) ℚ)).map (aeval y).toRingHom).submatrix
    (borderLeft i) (borderRight i) = (gramRead y).submatrix (borderLeft i) (borderRight i)
  have hy : (fun i : Fin 28 => (aeval y).toRingHom (X i : MvPolynomial (Fin 28) ℚ)) = y :=
    funext fun i => aeval_X y i
  rw [map_gramRead, hy]

private def probe : Fin 27 → ℚ :=
  ![0,0,0,0,0,0, 1,0,0,0,0,0, 2,0,0,0,0,0, 1,0,0,1,0,0, 1/4,1/4,1/4]

private def probeOutput : Fin 28 → ℚ :=
  ![5/4,7/4,0,0,1/4,11/4,0,0,1/2,0,0,0,19/4,0,0,1/2,0,0,0,0,0,0,0,0,1/4,0,0,0]

set_option maxRecDepth 8000 in
private theorem probe_output : moment probe = probeOutput := by
  funext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 18000 in
private theorem small_border_tangent (i j : Fin 3) :
    (detSmall 5 ((gramRead (outputJet probeOutput (minorCols j))).submatrix
      (borderLeft i) (borderRight i))).snd = (if i = j then 1/16 else 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Output gradients, after substituting the original model. -/
private noncomputable def normals : Matrix (Fin 3) (Fin 28) ParameterPoly :=
  fun i j => aeval polys (pderiv j (gramEquation i))

private theorem map_normals_probe (i j : Fin 3) :
    aeval probe (normals i (minorCols j)) = if i = j then 1/16 else 0 := by
  change aeval probe (aeval polys _) = _
  rw [comp_aeval_apply polys (aeval probe)]
  simp only [aeval_polys, probe_output]
  rw [← outputJet_snd, eval_gramEquation, ← detSmall_eq]
  exact small_border_tangent _ _

private theorem normal_det_ne_zero : (normals.submatrix id minorCols).det ≠ 0 := by
  intro hz
  have he := congrArg (aeval probe) hz
  rw [map_zero, AlgHom.map_det] at he
  have h : (aeval probe).mapMatrix (normals.submatrix id minorCols) =
      (1/16 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    ext i j
    simpa [Matrix.smul_apply, Matrix.one_apply] using map_normals_probe i j
  rw [h, Matrix.det_smul, Matrix.det_one] at he
  norm_num at he

private theorem normals_mul (h : ∀ i, aeval polys (gramEquation i) = 0) :
    normals * formalJacobian = 0 := by
  apply Matrix.ext
  intro i j
  have hh := congrArg (pderiv j) (h i)
  simpa only [Tier1.pderiv_substitute, map_zero, normals, formalJacobian, Matrix.mul_apply] using hh

private theorem generic_rank_le (h : ∀ i, aeval polys (gramEquation i) = 0) :
    (formalJacobian.map (algebraMap ParameterPoly (FractionRing ParameterPoly))).rank ≤ 25 := by
  let φ := algebraMap ParameterPoly (FractionRing ParameterPoly)
  have hN : ((normals.map φ).submatrix id minorCols).det ≠ 0 := by
    change (φ.mapMatrix (normals.submatrix id minorCols)).det ≠ 0
    rw [← φ.map_det]
    exact ((IsFractionRing.injective ParameterPoly (FractionRing ParameterPoly)).ne
      normal_det_ne_zero).trans_eq (map_zero φ)
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hN))
  have hm := Tier1.selected_rank_le (normals.map φ) id minorCols
  have hz : normals.map φ * formalJacobian.map φ = 0 := by rw [← Matrix.map_mul, normals_mul h]; simp
  have hs := Matrix.rank_add_rank_le_card_of_mul_eq_zero hz
  change (formalJacobian.map φ).rank ≤ 25
  simp only [Fintype.card_fin] at hr hs
  omega

/-- A row basis followed by a column basis selects a nonzero minor of the exact rank. -/
private theorem exists_rank_minor {m n : ℕ} {F : Type*} [Field F] (A : Matrix (Fin m) (Fin n) F) :
    ∃ (r : Fin A.rank → Fin m) (c : Fin A.rank → Fin n), (A.submatrix r c).det ≠ 0 := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : Fin A.rank → Fin m, LinearIndependent F (A.submatrix r id).row := by
    have hb := Submodule.exists_fun_fin_finrank_span_eq F (Set.range A.row)
    rw [← Matrix.rank_eq_finrank_span_row] at hb
    obtain ⟨v, hv, _, hi⟩ := hb
    choose r hr using hv
    refine ⟨r, ?_⟩
    convert hi using 1
    exact funext hr
  let B := A.submatrix r id
  have he : Bᵀ.rank = A.rank := by
    rw [Matrix.rank_transpose]
    simpa only [Fintype.card_fin] using hr.rank_matrix
  have hb := Submodule.exists_fun_fin_finrank_span_eq F (Set.range Bᵀ.row)
  rw [← Matrix.rank_eq_finrank_span_row, he] at hb
  obtain ⟨v, hv, _, hi⟩ := hb
  choose c hc using hv
  have hli : LinearIndependent F (A.submatrix r c)ᵀ.row := by
    convert hi using 1
    exact funext hc
  refine ⟨r, c, ?_⟩
  intro hz
  have ht : (A.submatrix r c)ᵀ.det = 0 := by rw [Matrix.det_transpose, hz]
  obtain ⟨v, hv, hv'⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr ht
  exact hv (Matrix.vecMul_injective_iff.mpr hli (hv'.trans (Matrix.zero_vecMul _).symm))

/-- Field specialization cannot increase the rank of a polynomial matrix beyond its generic rank. -/
theorem rank_specialization_le {m n : ℕ} {P F : Type*} [CommRing P] [IsDomain P] [Field F]
    (J : Matrix (Fin m) (Fin n) P) (φ : P →+* F) :
    (J.map φ).rank ≤ (J.map (algebraMap P (FractionRing P))).rank := by
  let ι := algebraMap P (FractionRing P)
  obtain ⟨r, c, h⟩ := exists_rank_minor (J.map φ)
  have h0 : (J.submatrix r c).det ≠ 0 := by
    intro hz
    apply h
    change (φ.mapMatrix (J.submatrix r c)).det = 0
    rw [← φ.map_det, hz, map_zero]
  have hg : ((J.map ι).submatrix r c).det ≠ 0 := by
    change (ι.mapMatrix (J.submatrix r c)).det ≠ 0
    rw [← ι.map_det]
    simpa only [map_zero] using (IsFractionRing.injective P (FractionRing P)).ne h0
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg))
  simpa only [hr, Fintype.card_fin] using Tier1.selected_rank_le (J.map ι) r c


/-- All three five by five border minors vanish for every normalized four-component mixture. -/
theorem gramEquations_zero {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 27 → R) (i : Fin 3) :
    aeval (moment θ) (gramEquation i) = 0 := by
  rw [eval_gramEquation, gramRead_model]
  exact gram_minor_four _ _ _ _

theorem generic_rank_le_25 : genericJacobian.rank ≤ 25 :=
  generic_rank_le (gramEquations_zero X)

/-- The generic upper bound survives even the singular and zero-weight parameter strata. -/
theorem rank_everywhere_le_25 {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F) :
    (jacobianAt θ).rank ≤ 25 :=
  (rank_specialization_le formalJacobian (aeval θ).toRingHom).trans generic_rank_le_25

end Tier1B.D6


namespace Tier1B.D6
open MvPolynomial

theorem generic_rank : genericJacobian.rank = 25 :=
  le_antisymm generic_rank_le_25 generic_rank_ge_25

theorem rank_on_locus {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F)
    (h : aeval θ minorPolynomial ≠ 0) : (jacobianAt θ).rank = 25 :=
  le_antisymm (rank_everywhere_le_25 θ) (rank_ge_25_on_locus θ h)

theorem real_witness_rank : (jacobianAt (fun j => (witness j : ℝ))).rank = 25 :=
  rank_on_locus _ real_witness_minor_ne_zero

/-- Exact rank of the normalized group averages on the same principal open set. -/
theorem averaged_rank_on_locus {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 27 → F)
    (h : aeval θ minorPolynomial ≠ 0) : (averageJacobianAt θ).rank = 25 := by
  rw [averageJacobianAt_rank]
  exact rank_on_locus θ h

theorem averaged_real_witness_rank : (averageJacobianAt (fun j => (witness j : ℝ))).rank = 25 :=
  averaged_rank_on_locus _ real_witness_minor_ne_zero

end Tier1B.D6
