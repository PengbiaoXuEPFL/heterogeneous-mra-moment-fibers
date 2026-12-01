import Tier1B.D6K4Rank
import Tier1.UpperCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Circle
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Fourier bandlimit transfer and the length-twelve rank jump

Signed-frequency words use real Cartesian parameters, ordered as three signals
with seven entries each, followed by two free weights. The final observation of
the boundary table is the new real quartic.
-/

namespace Tier1B.Band

open MvPolynomial
open scoped BigOperators Matrix ComplexConjugate

abbrev Row := List ℤ × Bool

variable {R S : Type*} [CommRing R] [CommRing S]

def cxMul (a b : R × R) : R × R :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

/-- Cartesian real and imaginary parts of the Fourier coefficients of a real signal. -/
def mode (x : Fin 7 → R) : ℤ → R × R
  | -3 => (x 5, -x 6)
  | -2 => (x 3, -x 4)
  | -1 => (x 1, -x 2)
  | 0 => (x 0, 0)
  | 1 => (x 1, x 2)
  | 2 => (x 3, x 4)
  | 3 => (x 5, x 6)
  | _ => (0, 0)

def wordVal (x : Fin 7 → R) : List ℤ → R × R
  | [] => (1,0)
  | n :: w => cxMul (mode x n) (wordVal x w)

def single (r : Row) (x : Fin 7 → R) : R :=
  if r.2 then (wordVal x r.1).2 else (wordVal x r.1).1

/-- Cartesian evaluation agrees with multiplication of actual complex Fourier coefficients. -/
theorem wordVal_complex (x : Fin 7 → ℝ) (w : List ℤ) :
    (⟨(wordVal x w).1,(wordVal x w).2⟩ : ℂ) =
      (w.map (fun n => (⟨(mode x n).1,(mode x n).2⟩ : ℂ))).prod := by
  induction w with
  | nil => rfl
  | cons n w ih =>
    simp only [List.map_cons, List.prod_cons, ← ih]
    rfl

def signalIndex (k : Fin 3) (t : Fin 7) : Fin 23 := ⟨7*k.val+t.val, by omega⟩
def signal (θ : Fin 23 → R) (k : Fin 3) (t : Fin 7) : R := θ (signalIndex k t)
def weight (θ : Fin 23 → R) : Fin 3 → R := ![θ 21, θ 22, 1-θ 21-θ 22]
def moment (θ : Fin 23 → R) (r : Row) : R := ∑ k, weight θ k * single r (signal θ k)

abbrev ParameterPoly := MvPolynomial (Fin 23) ℚ

noncomputable def polys (r : Row) : ParameterPoly := moment X r

noncomputable def formalJacobian {m : ℕ} (rows : Fin m → Row) :
    Matrix (Fin m) (Fin 23) ParameterPoly := fun i j => pderiv j (polys (rows i))
noncomputable def genericJacobian {m : ℕ} (rows : Fin m → Row) :=
  (formalJacobian rows).map (algebraMap ParameterPoly (FractionRing ParameterPoly))
noncomputable def jacobianAt {m : ℕ} [Algebra ℚ R] (rows : Fin m → Row) (θ : Fin 23 → R) :
    Matrix (Fin m) (Fin 23) R := (formalJacobian rows).map (aeval θ)

private theorem map_mode (f : R →+* S) (x : Fin 7 → R) (n : ℤ) :
    (f ((mode x n).1), f ((mode x n).2)) = mode (fun k => f (x k)) n := by
  unfold mode
  split <;> simp

private theorem map_word (f : R →+* S) (x : Fin 7 → R) (w : List ℤ) :
    (f ((wordVal x w).1), f ((wordVal x w).2)) = wordVal (fun k => f (x k)) w := by
  induction w with
  | nil => simp [wordVal]
  | cons n w ih =>
    simp only [wordVal, ← ih, ← map_mode f x n, cxMul, map_sub, map_mul, map_add]

theorem map_single (f : R →+* S) (r : Row) (x : Fin 7 → R) :
    f (single r x) = single r (fun k => f (x k)) := by
  unfold single
  rw [← map_word]
  split <;> rfl

theorem map_moment (f : R →+* S) (θ : Fin 23 → R) (r : Row) :
    f (moment θ r) = moment (fun k => f (θ k)) r := by
  simp only [moment, map_sum, map_mul, map_single]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  fin_cases k <;> simp [weight]

theorem aeval_polys [Algebra ℚ R] (θ : Fin 23 → R) (r : Row) :
    aeval θ (polys r) = moment θ r := by
  simpa [polys] using map_moment (aeval (R := ℚ) θ).toRingHom (X : Fin 23 → ParameterPoly) r

theorem moment_coordinate_hasDerivAt {m : ℕ} (rows : Fin m → Row) (θ : Fin 23 → ℝ)
    (i : Fin m) (j : Fin 23) :
    HasDerivAt (fun t : ℝ => moment (Function.update θ j t) (rows i))
      (jacobianAt rows θ i j) (θ j) := by
  simpa only [aeval_polys, jacobianAt, formalJacobian, Matrix.map_apply] using
    Tier1.polynomial_coordinate_hasDerivAt (polys (rows i)) θ j

def integerPoint : Fin 23 → ℤ := ![512,22,0,13,2,25,9,513,10,0,1,20,21,18,514,28,0,26,14,16,1,1,2]
def witness (i : Fin 23) : ℚ :=
  if i.val < 21 then (integerPoint i : ℚ) else (integerPoint i : ℚ)/6

theorem witness_positive_weights : ∀ k, 0 < weight witness k := by decide +kernel
def jet (θ : Fin 23 → ℚ) (j k : Fin 23) : DualNumber ℚ := ⟨θ k, if k = j then 1 else 0⟩

private theorem jet_fst (θ : Fin 23 → ℚ) (j : Fin 23) (p : ParameterPoly) :
    (aeval (jet θ j) p).fst = aeval θ p :=
  comp_aeval_apply (jet θ j) (TrivSqZeroExt.fstHom ℚ ℚ ℚ) p

private theorem jet_snd (θ : Fin 23 → ℚ) (j : Fin 23) (p : ParameterPoly) :
    (aeval (jet θ j) p).snd = aeval θ (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [jet_fst, jet, hp, mul_comm, add_comm]
    · simp [jet_fst, jet, hp, hi, mul_comm]

theorem jacobian_eq_jet {m : ℕ} (rows : Fin m → Row) (θ : Fin 23 → ℚ) (i : Fin m) (j : Fin 23) :
    jacobianAt rows θ i j = (moment (jet θ j) (rows i)).snd := by
  rw [← aeval_polys]
  exact (jet_snd θ j (polys (rows i))).symm

private def castDual : DualNumber ℤ →+* DualNumber ℚ where
  toFun x := ⟨(x.fst : ℚ), (x.snd : ℚ)⟩
  map_one' := by rfl
  map_zero' := by rfl
  map_add' x y := by ext <;> simp
  map_mul' x y := by ext <;> simp

def integerJet (j k : Fin 23) : DualNumber ℤ :=
  ⟨integerPoint k, if k = j then (if k.val < 21 then 1 else 6) else 0⟩

def weightJet (j : Fin 23) : Fin 3 → DualNumber ℤ := ![
  integerJet j 21, integerJet j 22, 6 - integerJet j 21 - integerJet j 22]

/-- All signal and independent-weight derivatives of six times the original moment. -/
def witnessCleared (r : Row) (j : Fin 23) : ℤ :=
  (∑ k, weightJet j k * single r (signal (integerJet j) k)).snd

private theorem cast_signalJet (j : Fin 23) (k : Fin 3) (t : Fin 7) :
    castDual (signal (integerJet j) k t) = signal (jet witness j) k t := by
  have h : (signalIndex k t).val < 21 := by dsimp [signalIndex]; omega
  ext <;> simp [castDual, signal, jet, integerJet, witness, h, apply_ite]

private theorem cast_weightJet (j : Fin 23) (k : Fin 3) :
    castDual (weightJet j k) = 6 * weight (jet witness j) k := by
  fin_cases k <;> fin_cases j <;> apply TrivSqZeroExt.ext <;> decide +kernel

theorem witnessCleared_source {m : ℕ} (rows : Fin m → Row) :
    Matrix.map (fun i j => witnessCleared (rows i) j) (Int.cast : ℤ → ℚ) = (6 : ℚ) • jacobianAt rows witness := by
  ext i j
  change ((∑ k, weightJet j k * single (rows i) (signal (integerJet j) k)).snd : ℚ) =
    6 * jacobianAt rows witness i j
  have he : castDual (∑ k, weightJet j k * single (rows i) (signal (integerJet j) k)) =
      6 * moment (jet witness j) (rows i) := by
    simp only [map_sum, map_mul, map_single, cast_weightJet, cast_signalJet,
      moment, Finset.mul_sum, mul_assoc]
  have hs := congrArg TrivSqZeroExt.snd he
  rw [jacobian_eq_jet]
  change ((∑ k, weightJet j k * single (rows i) (signal (integerJet j) k)).snd : ℚ) =
    (6 : ℚ) * (moment (jet witness j) (rows i)).snd + 0 * (moment (jet witness j) (rows i)).fst at hs
  simpa only [zero_mul, add_zero] using hs

end Tier1B.Band

namespace Tier1B.Band

open MvPolynomial
open scoped BigOperators Matrix

def sliceCol : Fin 20 → Fin 23 := ![0,1,3,4,5,6,7,8,10,11,12,13,14,15,17,18,19,20,21,22]
private def sliceIndex : Fin 23 → Option (Fin 20) :=
  ![some 0,some 1,none,some 2,some 3,some 4,some 5,some 6,some 7,none,some 8,some 9,
    some 10,some 11,some 12,some 13,none,some 14,some 15,some 16,some 17,some 18,some 19]

def sliceEmbed {R : Type*} [Zero R] (θ : Fin 20 → R) (k : Fin 23) : R :=
  match sliceIndex k with
  | none => 0
  | some j => θ j

theorem sliceEmbed_gauge {R : Type*} [Zero R] (θ : Fin 20 → R) :
    sliceEmbed θ 2 = 0 ∧ sliceEmbed θ 9 = 0 ∧ sliceEmbed θ 16 = 0 := ⟨rfl,rfl,rfl⟩

def sliceWitness : Fin 20 → ℚ := fun j => witness (sliceCol j)
theorem sliceEmbed_witness : sliceEmbed sliceWitness = witness := by
  funext i
  fin_cases i <;> decide +kernel

theorem sliceWitness_positive_first_modes : ∀ k, 0 < signal (sliceEmbed sliceWitness) k 1 := by
  decide +kernel

abbrev SlicePoly := MvPolynomial (Fin 20) ℚ

noncomputable def slicePolys (r : Row) : SlicePoly :=
  aeval (sliceEmbed (X : Fin 20 → SlicePoly)) (polys r)

noncomputable def sliceFormalJacobian {m : ℕ} (rows : Fin m → Row) :
    Matrix (Fin m) (Fin 20) SlicePoly := fun i j => pderiv j (slicePolys (rows i))
noncomputable def sliceGenericJacobian {m : ℕ} (rows : Fin m → Row) :=
  (sliceFormalJacobian rows).map (algebraMap SlicePoly (FractionRing SlicePoly))
noncomputable def sliceJacobianAt {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (rows : Fin m → Row) (θ : Fin 20 → R) : Matrix (Fin m) (Fin 20) R :=
  (sliceFormalJacobian rows).map (aeval θ)

private theorem eval_slice_embed {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 20 → R)
    (k : Fin 23) : aeval θ (sliceEmbed (X : Fin 20 → SlicePoly) k) = sliceEmbed θ k := by
  unfold sliceEmbed
  split <;> simp

theorem aeval_slicePolys {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 20 → R) (r : Row) :
    aeval θ (slicePolys r) = moment (sliceEmbed θ) r := by
  rw [slicePolys, comp_aeval_apply, aeval_polys]
  simp only [eval_slice_embed]

theorem sliceMoment_coordinate_hasDerivAt {m : ℕ} (rows : Fin m → Row) (θ : Fin 20 → ℝ)
    (i : Fin m) (j : Fin 20) :
    HasDerivAt (fun t : ℝ => moment (sliceEmbed (Function.update θ j t)) (rows i))
      (sliceJacobianAt rows θ i j) (θ j) := by
  simpa only [aeval_slicePolys, sliceJacobianAt, sliceFormalJacobian, Matrix.map_apply] using
    Tier1.polynomial_coordinate_hasDerivAt (slicePolys (rows i)) θ j

private theorem sliceIndex_iff (k : Fin 23) (j : Fin 20) :
    sliceIndex k = some j ↔ k = sliceCol j := by
  exact (by decide +kernel : ∀ (k' : Fin 23) (j' : Fin 20), sliceIndex k' = some j' ↔
    k' = sliceCol j') k j

private theorem slice_pderiv (j : Fin 20) (k : Fin 23) :
    pderiv j (sliceEmbed (X : Fin 20 → SlicePoly) k) = if k = sliceCol j then 1 else 0 := by
  simp only [← sliceIndex_iff]
  unfold sliceEmbed
  cases hi : sliceIndex k with
  | none => simp
  | some i =>
    by_cases h : i = j
    · subst i
      simp
    · simp [pderiv_X, h]

theorem sliceJacobianAt_eq {m : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R]
    (rows : Fin m → Row) (θ : Fin 20 → R) :
    sliceJacobianAt rows θ = (jacobianAt rows (sliceEmbed θ)).submatrix id sliceCol := by
  ext i j
  simp only [sliceJacobianAt, sliceFormalJacobian, Matrix.map_apply, slicePolys,
    Tier1.pderiv_substitute, slice_pderiv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Matrix.submatrix_apply, id_eq, jacobianAt, formalJacobian]
  rw [comp_aeval_apply]
  simp only [eval_slice_embed]

end Tier1B.Band

namespace Tier1B.Band

def oRows : Fin 25 → Row :=
  ![([0], false),
    ([-3, 3], false),
    ([-2, 2], false),
    ([-1, 1], false),
    ([0, 0], false),
    ([-3, 0, 3], false),
    ([-3, 1, 2], false),
    ([-2, 0, 2], false),
    ([-2, 1, 1], false),
    ([-1, 0, 1], false),
    ([0, 0, 0], false),
    ([-3, -3, 3, 3], false),
    ([-3, -2, 2, 3], false),
    ([-3, -1, 1, 3], false),
    ([-3, -1, 2, 2], false),
    ([-3, 0, 0, 3], false),
    ([-3, 0, 1, 2], false),
    ([-3, 1, 1, 1], false),
    ([-2, -2, 2, 2], false),
    ([-2, -1, 1, 2], false),
    ([-2, 0, 0, 2], false),
    ([-2, 0, 1, 1], false),
    ([-1, -1, 1, 1], false),
    ([-1, 0, 0, 1], false),
    ([0, 0, 0, 0], false)]

def soRows : Fin 31 → Row :=
  ![([0], false),
    ([-3, 3], false),
    ([-2, 2], false),
    ([-1, 1], false),
    ([0, 0], false),
    ([-3, 0, 3], false),
    ([-3, 1, 2], false),
    ([-3, 1, 2], true),
    ([-2, 0, 2], false),
    ([-2, 1, 1], false),
    ([-2, 1, 1], true),
    ([-1, 0, 1], false),
    ([0, 0, 0], false),
    ([-3, -3, 3, 3], false),
    ([-3, -2, 2, 3], false),
    ([-3, -1, 1, 3], false),
    ([-3, -1, 2, 2], false),
    ([-3, -1, 2, 2], true),
    ([-3, 0, 0, 3], false),
    ([-3, 0, 1, 2], false),
    ([-3, 0, 1, 2], true),
    ([-3, 1, 1, 1], false),
    ([-3, 1, 1, 1], true),
    ([-2, -2, 2, 2], false),
    ([-2, -1, 1, 2], false),
    ([-2, 0, 0, 2], false),
    ([-2, 0, 1, 1], false),
    ([-2, 0, 1, 1], true),
    ([-1, -1, 1, 1], false),
    ([-1, 0, 0, 1], false),
    ([0, 0, 0, 0], false)]

/-- The single additional real observation at length twelve, placed last. -/
def boundaryRows (i : Fin 26) : Row :=
  if h : i.val < 25 then oRows ⟨i.val,h⟩ else ([-3,-3,-3,-3],false)

end Tier1B.Band

namespace Tier1B.Band

private theorem list_sum_abs_bound {M : ℕ} (w : List ℤ) (hw : ∀ k ∈ w, |k| ≤ M) :
    |w.sum| ≤ w.length * (M : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    have ha := hw a (by simp)
    have ht := ih (fun k hk => hw k (by simp [hk]))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (abs_add_le ..).trans (by linarith)

/-- The frequency bound suffices for every number of factors up to the specified degree. -/
theorem no_alias {d M L : ℕ} (h : d*M < L) (w : List ℤ) (hd : w.length ≤ d)
    (hk : ∀ k ∈ w, |k| ≤ M) : w.sum ≡ 0 [ZMOD (L : ℤ)] ↔ w.sum = 0 := by
  constructor
  · intro hm
    apply Int.eq_zero_of_abs_lt_dvd (Int.modEq_zero_iff_dvd.mp hm)
    have hh : w.length*M < L := lt_of_le_of_lt (Nat.mul_le_mul_right M hd) h
    exact (list_sum_abs_bound w hk).trans_lt (by exact_mod_cast hh)
  · rintro hzero
    rw [hzero]

theorem no_alias_vector {d M L r : ℕ} (h : d*M < L) (hr : r ≤ d)
    (k : Fin r → ℤ) (hk : ∀ i, |k i| ≤ M) :
    (∑ i, k i) ≡ 0 [ZMOD (L : ℤ)] ↔ (∑ i, k i) = 0 := by
  simpa only [List.sum_ofFn] using no_alias h (List.ofFn k) (by simpa using hr)
    (by intro x hx; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx; exact hk i)

private def alphabet : List ℤ := [-3,-2,-1,0,1,2,3]
private def frequencyWords : ℕ → List (List ℤ)
  | 0 => [[]]
  | d+1 => alphabet.flatMap (fun k =>
      ((frequencyWords d).filter (fun w => w.all (fun j => decide (k ≤ j)))).map (k :: ·))

private theorem mem_frequencyWords {w : List ℤ} {d : ℕ} :
    w ∈ frequencyWords d ↔ w.length = d ∧ (∀ k ∈ w, |k| ≤ 3) ∧ w.Pairwise (· ≤ ·) := by
  have halpha (k : ℤ) : k ∈ alphabet ↔ |k| ≤ 3 := by
    simp [alphabet,abs_le]; omega
  induction d generalizing w with
  | zero => cases w <;> simp [frequencyWords]
  | succ d ih =>
    cases w with
    | nil => simp [frequencyWords]
    | cons a t =>
      simp only [frequencyWords,List.mem_flatMap,List.mem_map,List.mem_filter,List.all_eq_true,
        decide_eq_true_eq,List.cons.injEq,List.length_cons,Nat.succ.injEq,List.pairwise_cons,
        List.forall_mem_cons,halpha,ih]
      constructor
      · rintro ⟨k,hk,l,⟨⟨hl,hw,hs⟩,hb⟩,rfl,rfl⟩
        exact ⟨hl,⟨hk,hw⟩,hb,hs⟩
      · rintro ⟨ht,⟨ha,hw⟩,hb,hs⟩
        exact ⟨a,ha,t,⟨⟨ht,hw,hs⟩,hb⟩,rfl,rfl⟩

/-- Period zero encodes continuous rotations. Reflection retains one real part
per conjugate pair. Without reflection, a non-self-conjugate word also contributes its imaginary part. -/
def coordinates (reflect : Bool) (L : ℕ) : List Row :=
  ([1,2,3,4].flatMap frequencyWords).flatMap fun w =>
    let opposite := w.reverse.map Neg.neg
    if w.sum % (L : ℤ) = 0 ∧ w ≤ opposite then
      if reflect || w == opposite then [(w,false)] else [(w,false),(w,true)]
    else []

theorem coordinate_transfer (reflect : Bool) {L : ℕ} (h : 13 ≤ L) :
    coordinates reflect L = coordinates reflect 0 := by
  apply List.flatMap_congr
  intro w hw
  obtain ⟨d,hd,hw⟩ := List.mem_flatMap.mp hw
  obtain ⟨hlen,hbound,_⟩ := mem_frequencyWords.mp hw
  have hd' : d ≤ 4 := by simp at hd; omega
  have hh := no_alias (d := 4) (M := 3) (L := L) (by omega) w (hlen ▸ hd') hbound
  have H : w.sum % (L : ℤ) = 0 ↔ w.sum = 0 := by simpa only [Int.ModEq,Int.zero_emod] using hh
  simp only [H,Nat.cast_zero,Int.emod_zero]

theorem o2_coordinate_table : coordinates true 0 = List.ofFn oRows := by decide +kernel
theorem so2_coordinate_table : coordinates false 0 = List.ofFn soRows := by decide +kernel
theorem boundary_coordinate_table : (coordinates true 12).Perm (List.ofFn boundaryRows) := by decide +kernel

theorem discrete_coordinate_tables {L : ℕ} (h : 13 ≤ L) :
    coordinates true L = List.ofFn oRows ∧ coordinates false L = List.ofFn soRows :=
  ⟨(coordinate_transfer true h).trans o2_coordinate_table,
   (coordinate_transfer false h).trans so2_coordinate_table⟩

/-- The only additional real-coordinate word at the boundary is the fourth power of harmonic three. -/
theorem boundary_jump_words :
    (coordinates true 12).Perm (([-3,-3,-3,-3],false) :: coordinates true 0) := by decide +kernel

end Tier1B.Band

namespace Tier1B.Band

open scoped BigOperators ComplexConjugate

def thirdHarmonic (x : Fin 7 → ℝ) : ℂ := ⟨x 5,x 6⟩

theorem alias_real_fourth (x : Fin 7 → ℝ) :
    single ([-3,-3,-3,-3], false) x = ((thirdHarmonic x)^4).re := by
  have h := congrArg Complex.re (wordVal_complex x [-3,-3,-3,-3])
  change single ([-3,-3,-3,-3],false) x =
    ((conj (thirdHarmonic x)) * (conj (thirdHarmonic x) * (conj (thirdHarmonic x) *
      (conj (thirdHarmonic x) * 1)))).re at h
  rw [h, ← Complex.conj_re ((thirdHarmonic x)^4), map_pow]
  congr 1
  ring

theorem boundary_moment_real_fourth (θ : Fin 23 → ℝ) :
    moment θ ([-3,-3,-3,-3],false) =
      ∑ k, weight θ k * ((thirdHarmonic (signal θ k))^4).re := by
  simp only [moment, alias_real_fourth]

end Tier1B.Band

namespace Tier1B.Band

open scoped BigOperators ComplexConjugate

def spectrum (x : Fin 7 → ℝ) (k : ℤ) : ℂ := ⟨(mode x k).1,(mode x k).2⟩

def spectralWord (a : ℤ → ℂ) (w : List ℤ) : ℂ := (w.map a).prod
noncomputable def rotatedSpectrum (ζ : ℂ) (a : ℤ → ℂ) (k : ℤ) : ℂ := ζ^k * a k

theorem spectralWord_physical (x : Fin 7 → ℝ) (w : List ℤ) :
    spectralWord (spectrum x) w = ⟨(wordVal x w).1,(wordVal x w).2⟩ :=
  (wordVal_complex x w).symm

theorem rotated_word (ζ : ℂ) (hζ : ζ ≠ 0) (a : ℤ → ℂ) (w : List ℤ) :
    spectralWord (rotatedSpectrum ζ a) w = ζ^w.sum * spectralWord a w := by
  induction w with
  | nil => simp [spectralWord]
  | cons k w ih =>
    change (ζ^k*a k)*spectralWord (rotatedSpectrum ζ a) w =
      ζ^(k+w.sum)*(a k*spectralWord a w)
    rw [ih, zpow_add₀ hζ]
    ring

/-- The simultaneous conjugation associated with reflection acts on the entire monomial. -/
theorem reflected_word (a : ℤ → ℂ) (w : List ℤ) :
    spectralWord (fun k => conj (a k)) w = conj (spectralWord a w) := by
  simp only [spectralWord, map_list_prod, List.map_map, Function.comp_def]

theorem reflected_word_components (a : ℤ → ℂ) (w : List ℤ) :
    (spectralWord (fun k => conj (a k)) w).re = (spectralWord a w).re ∧
    (spectralWord (fun k => conj (a k)) w).im = -(spectralWord a w).im := by
  simp only [reflected_word, Complex.conj_re, Complex.conj_im, and_self]

private def testSignal : Fin 7 → ℝ := ![1,1,0,1,0,1,0]

private theorem testWord_one (w : List ℤ) (hw : ∀ k ∈ w, |k| ≤ 3) :
    spectralWord (spectrum testSignal) w = 1 := by
  induction w with
  | nil => rfl
  | cons k t ih =>
    have hk := abs_le.mp (hw k (by simp))
    have h₁ : spectrum testSignal k = 1 := by
      obtain ⟨hkl,hku⟩ := hk
      interval_cases k <;> apply Complex.ext <;> norm_num [spectrum, mode, testSignal] <;> rfl
    change spectrum testSignal k * spectralWord (spectrum testSignal) t = 1
    rw [h₁, ih (fun j hj => hw j (List.mem_cons_of_mem _ hj)), mul_one]

private theorem invariant_iff (ζ : ℂ) (hζ : ζ ≠ 0) (w : List ℤ) (hw : ∀ k ∈ w, |k| ≤ 3) :
    (∀ x, spectralWord (rotatedSpectrum ζ (spectrum x)) w = spectralWord (spectrum x) w) ↔
      ζ^w.sum = 1 := by
  constructor
  · intro h
    simpa only [rotated_word ζ hζ, testWord_one w hw, mul_one] using h testSignal
  · intro h x
    rw [rotated_word ζ hζ, h, one_mul]

private theorem primitive_character {L : ℕ} (hL : L ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (k : ℤ) : ζ^k = 1 ↔ (L : ℤ) ∣ k := by
  let z : ℂˣ := (hζ.isUnit hL).unit
  have h := (IsPrimitiveRoot.coe_units_iff.mp (show IsPrimitiveRoot (z : ℂ) L from hζ)).zpow_eq_one_iff_dvd k
  simpa only [Units.ext_iff, Units.val_zpow_eq_zpow_val, Units.val_one, z, IsUnit.unit_spec] using h

theorem discrete_word_invariant_iff {L : ℕ} (hL : L ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (w : List ℤ) (hw : ∀ k ∈ w, |k| ≤ 3) :
    (∀ x, spectralWord (rotatedSpectrum ζ (spectrum x)) w = spectralWord (spectrum x) w) ↔
      w.sum % (L : ℤ) = 0 := by
  have he : ζ ≠ 0 := by
    intro hz
    simpa [hz,hL] using hζ.pow_eq_one
  rw [invariant_iff ζ he w hw, primitive_character hL hζ, Int.dvd_iff_emod_eq_zero]

theorem continuous_word_invariant_iff (w : List ℤ) (hw : ∀ k ∈ w, |k| ≤ 3) :
    (∀ (ζ : ℂ), ‖ζ‖ = 1 → ∀ x,
      spectralWord (rotatedSpectrum ζ (spectrum x)) w = spectralWord (spectrum x) w) ↔
      w.sum = 0 := by
  constructor
  · intro H
    let n := w.sum.natAbs+1
    have hn : n ≠ 0 := Nat.succ_ne_zero _
    have hp := Complex.isPrimitiveRoot_exp n hn
    have hNorm := hp.norm'_eq_one hn
    have hd := (discrete_word_invariant_iff hn hp w hw).mp (H _ hNorm)
    have hlt : w.sum.natAbs < (n : ℤ).natAbs := by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Int.dvd_of_emod_eq_zero hd) hlt
  · intro hw₀ ζ hζ x
    rw [rotated_word, hw₀, zpow_zero, one_mul]
    exact norm_ne_zero_iff.mp (hζ ▸ one_ne_zero)

end Tier1B.Band

namespace Tier1B.Band
open scoped ComplexConjugate BigOperators

theorem real_spectrum_symmetry (x : Fin 7 → ℝ) (k : ℤ) (hk : |k| ≤ 3) :
    spectrum x (-k) = conj (spectrum x k) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hk
  interval_cases k <;> apply Complex.ext <;> norm_num [spectrum,mode]

theorem rotated_spectrum_symmetry (ζ : ℂ) (hζ : ‖ζ‖ = 1) (x : Fin 7 → ℝ)
    (k : ℤ) (hk : |k| ≤ 3) :
    rotatedSpectrum ζ (spectrum x) (-k) = conj (rotatedSpectrum ζ (spectrum x) k) := by
  simp only [rotatedSpectrum, real_spectrum_symmetry x k hk, map_mul, map_zpow₀, zpow_neg,
    ← Complex.inv_eq_conj hζ, inv_zpow]

end Tier1B.Band

namespace Tier1B.Band
open scoped BigOperators

/-- The Reynolds average over all L discrete rotations is the zero-frequency filter. -/
theorem cyclic_mean {L : ℕ} (hL : L ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (a : ℤ → ℂ) (w : List ℤ) :
    (∑ j ∈ Finset.range L, spectralWord (rotatedSpectrum (ζ^j) a) w) / L =
      if w.sum % (L : ℤ) = 0 then spectralWord a w else 0 := by
  have hn : ζ ≠ 0 := by intro he; simpa [he,hL] using hζ.pow_eq_one
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL
  have he (j : ℕ) : (ζ^j)^w.sum = (ζ^w.sum)^j := by
    rw [← zpow_natCast, ← zpow_natCast (ζ^w.sum), ← zpow_mul, mul_comm, zpow_mul]
  simp only [rotated_word _ (pow_ne_zero _ hn), he, ← Finset.sum_mul]
  split
  next h =>
    have hOne := (primitive_character hL hζ _).mpr (Int.dvd_of_emod_eq_zero h)
    simp [hOne,hL']
  next h =>
    have hne : ζ^w.sum ≠ 1 := fun e => h (Int.emod_eq_zero_of_dvd ((primitive_character hL hζ _).mp e))
    rw [geom_sum_eq hne, ← he, hζ.pow_eq_one, one_zpow]
    simp

end Tier1B.Band

namespace Tier1B.Band
open scoped ComplexConjugate BigOperators

private def harmonicNumber (i : Fin 7) : ℤ := (i.val : ℤ) - 3

/-- Real samples of a bandlimited trigonometric polynomial with spectrum `a` on modes `−3..3`. -/
noncomputable def bandSignal {L : ℕ} (ζ : ℂ) (a : ℤ → ℂ) (t : Fin L) : ℝ :=
  (∑ i : Fin 7, a (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ t.val).re

/-- Real samples of the trigonometric polynomial with frequencies −3 through 3. -/
noncomputable def sampleFourier {L : ℕ} (ζ : ℂ) (x : Fin 7 → ℝ) (t : Fin L) : ℝ :=
  bandSignal ζ (spectrum x) t

/-- Cyclic shift of a discrete length-L signal: `(S^s y)_t = y_{t-s}`. -/
def sampleShift {L : ℕ} (hL : 0 < L) (s : ℕ) (y : Fin L → ℝ) (t : Fin L) : ℝ :=
  y ⟨(t.val + L - s % L) % L, Nat.mod_lt _ hL⟩

/-- Reflection of a discrete length-L signal: `(R y)_t = y_{-t}`. -/
def sampleReflect {L : ℕ} (hL : 0 < L) (y : Fin L → ℝ) (t : Fin L) : ℝ :=
  y ⟨(L - t.val % L) % L, Nat.mod_lt _ hL⟩

private theorem spectrum_conj_symm (x : Fin 7 → ℝ) (i : Fin 7) :
    conj (spectrum x (harmonicNumber i)) = spectrum x (harmonicNumber (Fin.revPerm i)) := by
  fin_cases i <;> apply Complex.ext <;> simp [harmonicNumber, spectrum, mode, Fin.revPerm, Fin.rev]

private theorem rotatedSpectrum_conj_symm {u : ℂ} (hu : ‖u‖ = 1) {a : ℤ → ℂ}
    (ha : ∀ i : Fin 7, conj (a (harmonicNumber i)) = a (harmonicNumber (Fin.revPerm i)))
    (i : Fin 7) :
    conj (rotatedSpectrum u a (harmonicNumber i)) =
      rotatedSpectrum u a (harmonicNumber (Fin.revPerm i)) := by
  have hrev : harmonicNumber (Fin.revPerm i) = -harmonicNumber i := by
    fin_cases i <;> decide +kernel
  have huc : conj u = u⁻¹ := (Complex.inv_eq_conj hu).symm
  rw [rotatedSpectrum, rotatedSpectrum, map_mul, map_zpow₀, huc, ha i, hrev, inv_zpow']

private theorem conj_spectrum_conj_symm {a : ℤ → ℂ}
    (ha : ∀ i : Fin 7, conj (a (harmonicNumber i)) = a (harmonicNumber (Fin.revPerm i)))
    (i : Fin 7) :
    conj (conj (a (harmonicNumber i))) = conj (a (harmonicNumber (Fin.revPerm i))) := by
  rw [← ha i, Complex.conj_conj]

private theorem bandSignal_cast {L : ℕ} {ζ : ℂ} (hL : L ≠ 0) (hζ : IsPrimitiveRoot ζ L)
    {a : ℤ → ℂ}
    (ha : ∀ i : Fin 7, conj (a (harmonicNumber i)) = a (harmonicNumber (Fin.revPerm i)))
    (t : Fin L) : (bandSignal ζ a t : ℂ) =
      ∑ i : Fin 7, a (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ t.val := by
  apply Complex.conj_eq_iff_re.mp
  have hrev (i : Fin 7) : harmonicNumber (Fin.revPerm i) = -harmonicNumber i := by
    fin_cases i <;> decide +kernel
  have hc : conj ζ = ζ⁻¹ := (Complex.inv_eq_conj (hζ.norm'_eq_one hL)).symm
  rw [map_sum]
  calc
    _ = ∑ i : Fin 7, a (harmonicNumber (Fin.revPerm i)) *
          (ζ ^ harmonicNumber (Fin.revPerm i)) ^ t.val := by
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul, map_pow, map_zpow₀, ha i, hc, hrev, inv_zpow']
    _ = _ := Equiv.sum_comp (Fin.revPerm : Fin 7 ≃ Fin 7)
      (fun i => a (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ t.val)

private theorem sampleFourier_cast {L : ℕ} {ζ : ℂ} (hL : L ≠ 0) (hζ : IsPrimitiveRoot ζ L)
    (x : Fin 7 → ℝ) (t : Fin L) : (sampleFourier ζ x t : ℂ) =
      ∑ i : Fin 7, spectrum x (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ t.val :=
  bandSignal_cast hL hζ (spectrum_conj_symm x) t

private theorem zpow_eq_of_sub_dvd {L : ℕ} (hL : L ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    {m n : ℤ} (h : (L : ℤ) ∣ m - n) : ζ ^ m = ζ ^ n := by
  obtain ⟨q, hq⟩ := h
  have hz : ζ ≠ 0 := (hζ.isUnit hL).ne_zero
  have hm : m = n + (L : ℤ) * q := by linarith
  rw [hm, zpow_add₀ hz, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, mul_one]

private theorem nat_mod_sub_dvd (L n : ℕ) :
    (L : ℤ) ∣ ((n % L : ℕ) : ℤ) - (n : ℤ) := by
  refine ⟨-((n / L : ℕ) : ℤ), ?_⟩
  have h : (L : ℤ) * ((n / L : ℕ) : ℤ) + ((n % L : ℕ) : ℤ) = (n : ℤ) := by
    exact_mod_cast Nat.div_add_mod n L
  linarith

private theorem bandSignal_shift {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (s : ℕ) (a : ℤ → ℂ) (t : Fin L) :
    sampleShift hL s (bandSignal ζ a) t =
      bandSignal ζ (rotatedSpectrum (ζ ^ (-(s : ℤ))) a) t := by
  unfold sampleShift bandSignal rotatedSpectrum
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hz : ζ ≠ 0 := (hζ.isUnit (by omega)).ne_zero
  have hidx : (L : ℤ) ∣ ((((t.val + L - s % L) % L : ℕ) : ℤ) - ((t.val : ℤ) - (s : ℤ))) := by
    have hle : s % L ≤ t.val + L := le_trans (Nat.mod_lt s hL).le (Nat.le_add_left L t.val)
    have hsub : (((t.val + L - s % L) % L : ℕ) : ℤ) - ((t.val : ℤ) - (s : ℤ)) =
        ((((t.val + L - s % L) % L : ℕ) : ℤ) - ((t.val + L - s % L : ℕ) : ℤ)) -
        (((s % L : ℕ) : ℤ) - (s : ℤ)) + (L : ℤ) := by
      rw [Int.ofNat_sub hle, Nat.cast_add]
      ring
    rw [hsub]
    exact dvd_add (dvd_sub (nat_mod_sub_dvd L _) (nat_mod_sub_dvd L s)) (dvd_refl _)
  have hexp : (ζ ^ harmonicNumber i) ^ ((t.val + L - s % L) % L) =
      ζ ^ (-(s : ℤ) * harmonicNumber i) * (ζ ^ harmonicNumber i) ^ t.val := by
    rw [← zpow_natCast, ← zpow_natCast (ζ ^ harmonicNumber i), ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ hz]
    apply zpow_eq_of_sub_dvd (by omega) hζ
    have hm : harmonicNumber i * (((t.val + L - s % L) % L : ℕ) : ℤ) -
        (-(s : ℤ) * harmonicNumber i + harmonicNumber i * (t.val : ℤ)) =
        harmonicNumber i * ((((t.val + L - s % L) % L : ℕ) : ℤ) - ((t.val : ℤ) - (s : ℤ))) := by
      ring
    rw [hm]
    exact dvd_mul_of_dvd_right hidx _
  rw [hexp, zpow_mul]
  ring

private theorem bandSignal_reflect {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    {a : ℤ → ℂ}
    (ha : ∀ i : Fin 7, conj (a (harmonicNumber i)) = a (harmonicNumber (Fin.revPerm i)))
    (t : Fin L) :
    sampleReflect hL (bandSignal ζ a) t = bandSignal ζ (fun k => conj (a k)) t := by
  unfold sampleReflect bandSignal
  have hrev (i : Fin 7) : harmonicNumber (Fin.revPerm i) = -harmonicNumber i := by
    fin_cases i <;> decide +kernel
  have hidx : (L : ℤ) ∣ ((((L - t.val % L) % L : ℕ) : ℤ) + (t.val : ℤ)) := by
    have hmod : t.val % L = t.val := Nat.mod_eq_of_lt t.isLt
    have hle : t.val ≤ L := t.isLt.le
    have hsub : (((L - t.val % L) % L : ℕ) : ℤ) + (t.val : ℤ) =
        ((((L - t.val % L) % L : ℕ) : ℤ) - ((L - t.val % L : ℕ) : ℤ)) + (L : ℤ) := by
      rw [hmod, Int.ofNat_sub hle]
      ring
    rw [hsub]
    exact dvd_add (nat_mod_sub_dvd L _) (dvd_refl _)
  have hexp (i : Fin 7) : (ζ ^ harmonicNumber i) ^ ((L - t.val % L) % L) =
      (ζ ^ (-harmonicNumber i)) ^ t.val := by
    rw [← zpow_natCast, ← zpow_natCast (ζ ^ (-harmonicNumber i)), ← zpow_mul, ← zpow_mul]
    apply zpow_eq_of_sub_dvd (by omega) hζ
    have hm : harmonicNumber i * (((L - t.val % L) % L : ℕ) : ℤ) -
        (-harmonicNumber i) * (t.val : ℤ) =
        harmonicNumber i * ((((L - t.val % L) % L : ℕ) : ℤ) + (t.val : ℤ)) := by
      ring
    rw [hm]
    exact dvd_mul_of_dvd_right hidx _
  congr 1
  calc
    ∑ i : Fin 7, a (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ ((L - t.val % L) % L)
      = ∑ i : Fin 7, a (harmonicNumber (Fin.revPerm i)) *
          (ζ ^ harmonicNumber (Fin.revPerm i)) ^ ((L - t.val % L) % L) := by
        symm
        exact Equiv.sum_comp (Fin.revPerm : Fin 7 ≃ Fin 7)
          (fun i => a (harmonicNumber i) * (ζ ^ harmonicNumber i) ^ ((L - t.val % L) % L))
    _ = ∑ i : Fin 7, conj (a (harmonicNumber i)) * (ζ ^ harmonicNumber i) ^ t.val := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← ha i, hexp (Fin.revPerm i), hrev, neg_neg]


private theorem sampled_orthogonality {L : ℕ} {ζ : ℂ} (hL : 6 < L) (hζ : IsPrimitiveRoot ζ L)
    (i j : Fin 7) : (∑ t : Fin L, (ζ ^ (harmonicNumber i - harmonicNumber j)) ^ t.val) =
      if i = j then (L : ℂ) else 0 := by
  by_cases hij : i = j
  · subst j
    simp
  rw [if_neg hij, Fin.sum_univ_eq_sum_range]
  have hz : (ζ ^ (harmonicNumber i - harmonicNumber j)) ^ L = 1 := by
    rw [← zpow_natCast, ← zpow_mul, Int.mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
  have hne : ζ ^ (harmonicNumber i - harmonicNumber j) ≠ 1 := by
    intro h
    have hd := (primitive_character (by omega) hζ _).mp h
    have hlt : |harmonicNumber i - harmonicNumber j| < (L : ℤ) := by
      rw [abs_lt]
      unfold harmonicNumber
      constructor <;> omega
    have heq := Int.eq_zero_of_abs_lt_dvd hd hlt
    apply hij
    apply Fin.ext
    unfold harmonicNumber at heq
    omega
  have h := geom_sum_mul (ζ ^ (harmonicNumber i - harmonicNumber j)) L
  rw [hz, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

/-- The normalized discrete Fourier coefficient in frequency k of the physical real samples. -/
noncomputable def sampledCoefficient {L : ℕ} (ζ : ℂ) (y : Fin L → ℝ) (k : ℤ) : ℂ :=
  (∑ t : Fin L, (y t : ℂ) * (ζ ^ (-k)) ^ t.val) / (L : ℂ)

private theorem sampledCoefficient_bandSignal {L : ℕ} {ζ : ℂ} (hL : 6 < L)
    (hζ : IsPrimitiveRoot ζ L) {a : ℤ → ℂ}
    (ha : ∀ i : Fin 7, conj (a (harmonicNumber i)) = a (harmonicNumber (Fin.revPerm i)))
    (i : Fin 7) :
    sampledCoefficient ζ (bandSignal (L := L) ζ a) (harmonicNumber i) = a (harmonicNumber i) := by
  unfold sampledCoefficient
  have hL₀ : L ≠ 0 := by omega
  have hn : (L : ℂ) ≠ 0 := by exact_mod_cast hL₀
  apply (div_eq_iff hn).mpr
  have hz : ζ ≠ 0 := (hζ.isUnit hL₀).ne_zero
  simp_rw [bandSignal_cast hL₀ hζ ha, Finset.sum_mul, mul_assoc, ← mul_pow,
    ← zpow_add₀ hz, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sampled_orthogonality hL hζ]
  simp [mul_ite]

/-- Discrete Fourier readback recovers the original complex coefficients for every L ≥ 7. -/
theorem sampledCoefficient_recovers {L : ℕ} {ζ : ℂ} (hL : 6 < L) (hζ : IsPrimitiveRoot ζ L)
    (x : Fin 7 → ℝ) (i : Fin 7) :
    sampledCoefficient ζ (sampleFourier (L := L) ζ x) ((i.val : ℤ) - 3) = spectrum x ((i.val : ℤ) - 3) :=
  sampledCoefficient_bandSignal hL hζ (spectrum_conj_symm x) i

/-- Shifting a sampled bandlimited signal multiplies each Fourier mode by the shift character. -/
theorem sampleFourier_shift {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (s : ℕ) (x : Fin 7 → ℝ) :
    sampleShift hL s (sampleFourier ζ x) =
      bandSignal ζ (rotatedSpectrum (ζ ^ (-(s : ℤ))) (spectrum x)) := by
  funext t
  exact bandSignal_shift hL hζ s (spectrum x) t

/-- Reflecting a sampled bandlimited signal conjugates each Fourier mode. -/
theorem sampleFourier_reflect {L : ℕ} (hL : 0 < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (x : Fin 7 → ℝ) :
    sampleReflect hL (sampleFourier ζ x) =
      bandSignal ζ (fun k => conj (spectrum x k)) := by
  funext t
  exact bandSignal_reflect hL hζ (spectrum_conj_symm x) t

/-- Time-domain cyclic shift intertwines sampled DFT readback with `rotatedSpectrum`. -/
theorem sampledCoefficient_shift {L : ℕ} {ζ : ℂ} (hL : 6 < L) (hζ : IsPrimitiveRoot ζ L)
    (s : ℕ) (x : Fin 7 → ℝ) (i : Fin 7) :
    sampledCoefficient ζ (sampleShift (show 0 < L by omega) s (sampleFourier (L := L) ζ x)) (harmonicNumber i) =
      rotatedSpectrum (ζ ^ (-(s : ℤ))) (spectrum x) (harmonicNumber i) := by
  rw [sampleFourier_shift (show 0 < L by omega) hζ s x]
  have hu : ‖ζ ^ (-(s : ℤ))‖ = 1 := by
    rw [norm_zpow, hζ.norm'_eq_one (by omega), one_zpow]
  exact sampledCoefficient_bandSignal hL hζ (rotatedSpectrum_conj_symm hu (spectrum_conj_symm x)) i

/-- Time-domain reflection intertwines sampled DFT readback with complex conjugation. -/
theorem sampledCoefficient_reflect {L : ℕ} {ζ : ℂ} (hL : 6 < L) (hζ : IsPrimitiveRoot ζ L)
    (x : Fin 7 → ℝ) (i : Fin 7) :
    sampledCoefficient ζ (sampleReflect (show 0 < L by omega) (sampleFourier (L := L) ζ x)) (harmonicNumber i) =
      conj (spectrum x (harmonicNumber i)) := by
  rw [sampleFourier_reflect (show 0 < L by omega) hζ x]
  exact sampledCoefficient_bandSignal hL hζ (conj_spectrum_conj_symm (spectrum_conj_symm x)) i

private theorem sampledCoefficient_reflect_shift {L : ℕ} {ζ : ℂ} (hL : 6 < L)
    (hζ : IsPrimitiveRoot ζ L) (s : ℕ) (x : Fin 7 → ℝ) (i : Fin 7) :
    sampledCoefficient ζ
        (sampleReflect (show 0 < L by omega) (sampleShift (show 0 < L by omega) s (sampleFourier (L := L) ζ x)))
        (harmonicNumber i) =
      conj (rotatedSpectrum (ζ ^ (-(s : ℤ))) (spectrum x) (harmonicNumber i)) := by
  rw [sampleFourier_shift (show 0 < L by omega) hζ s x]
  have hu : ‖ζ ^ (-(s : ℤ))‖ = 1 := by
    rw [norm_zpow, hζ.norm'_eq_one (by omega), one_zpow]
  have hrot := rotatedSpectrum_conj_symm hu (spectrum_conj_symm x)
  have href : sampleReflect (show 0 < L by omega) (bandSignal ζ (rotatedSpectrum (ζ ^ (-(s : ℤ))) (spectrum x))) =
      bandSignal ζ (fun k => conj (rotatedSpectrum (ζ ^ (-(s : ℤ))) (spectrum x) k)) := by
    funext t
    exact bandSignal_reflect (show 0 < L by omega) hζ hrot t
  rw [href]
  exact sampledCoefficient_bandSignal hL hζ (conj_spectrum_conj_symm hrot) i

/-- The seven real Fourier coordinates parametrize the sampled bandlimited subspace without loss. -/
theorem sampleFourier_injective {L : ℕ} {ζ : ℂ} (hL : 6 < L) (hζ : IsPrimitiveRoot ζ L) :
    Function.Injective (sampleFourier (L := L) ζ) := by
  intro x y hxy
  have h (i : Fin 7) : spectrum x (harmonicNumber i) = spectrum y (harmonicNumber i) := by
    calc
      _ = sampledCoefficient ζ (sampleFourier (L := L) ζ x) (harmonicNumber i) :=
        (sampledCoefficient_recovers hL hζ x i).symm
      _ = _ := by rw [hxy]; exact sampledCoefficient_recovers hL hζ y i
  funext j
  fin_cases j
  · exact congrArg Complex.re (h 3)
  · exact congrArg Complex.re (h 4)
  · exact congrArg Complex.im (h 4)
  · exact congrArg Complex.re (h 5)
  · exact congrArg Complex.im (h 5)
  · exact congrArg Complex.re (h 6)
  · exact congrArg Complex.im (h 6)

end Tier1B.Band

namespace Tier1B.Band
open MeasureTheory
open scoped BigOperators

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

/-- Each nontrivial circle character integrates to zero under normalized Haar measure. -/
theorem circle_mean (μ : Measure Circle) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (a : ℤ → ℂ) (w : List ℤ) :
    (∫ z : Circle, spectralWord (rotatedSpectrum (z : ℂ) a) w ∂μ) =
      if w.sum = 0 then spectralWord a w else 0 := by
  simp_rw [rotated_word _ (Circle.coe_ne_zero _) a w]
  rw [integral_mul_const]
  split
  next h =>
    simp [h]
  next h =>
    let n := w.sum.natAbs+1
    have hn : n ≠ 0 := Nat.succ_ne_zero _
    let r := Complex.exp (2*Real.pi*Complex.I/n)
    have hp : IsPrimitiveRoot r n := Complex.isPrimitiveRoot_exp n hn
    let t : Circle := ⟨r, mem_sphere_zero_iff_norm.mpr (hp.norm'_eq_one hn)⟩
    have ht : (t : ℂ)^w.sum ≠ 1 := by
      intro he
      have hd := (primitive_character hn hp _).mp he
      exact h <| Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; exact Nat.lt_succ_self _)
    have hi := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z : ℂ)^w.sum) t
    simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at hi
    have hzero : ((t : ℂ)^w.sum-1) * (∫ z : Circle, (z : ℂ)^w.sum ∂μ) = 0 := by
      rw [sub_mul, one_mul, hi, sub_self]
    rw [(mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr ht), zero_mul]

/-- Normalization on the compact unit circle gives total mass one. -/
noncomputable def circleHaar : Measure Circle := Measure.haarMeasure ⊤
  deriving Measure.IsHaarMeasure

instance : IsProbabilityMeasure circleHaar :=
  ⟨Measure.haarMeasure_self⟩

/-- The actual normalized finite and Haar averages agree for every spectral input
and every word within the no-alias degree bound. -/
theorem bandlimited_average_transfer {d M L : ℕ} (h : d*M < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (a : ℤ → ℂ) (w : List ℤ) (hd : w.length ≤ d) (hw : ∀ k ∈ w, |k| ≤ M) :
    (∑ j ∈ Finset.range L, spectralWord (rotatedSpectrum (ζ^j) a) w) / L =
    ∫ z : Circle, spectralWord (rotatedSpectrum (z : ℂ) a) w ∂circleHaar := by
  rw [cyclic_mean (by omega) hζ, circle_mean]
  have he := no_alias h w hd hw
  simpa only [Int.ModEq, Int.zero_emod] using if_congr he rfl rfl

/-- Averaging over the identity and simultaneous conjugation is the real-part projection. -/
theorem reflection_average (z : ℂ) : (z + (starRingEnd ℂ) z)/2 = (z.re : ℂ) := by
  apply Complex.ext <;> simp

/-- Including the L reflected poses projects the common rotation average onto its real part. -/
theorem dihedral_average_transfer {d M L : ℕ} (h : d*M < L) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    (a : ℤ → ℂ) (w : List ℤ) (hd : w.length ≤ d) (hw : ∀ k ∈ w, |k| ≤ M) :
    (∑ j ∈ Finset.range L, (spectralWord (rotatedSpectrum (ζ^j) a) w +
      (starRingEnd ℂ) (spectralWord (rotatedSpectrum (ζ^j) a) w))) / (2*L) =
    ((∫ z : Circle, spectralWord (rotatedSpectrum (z : ℂ) a) w ∂circleHaar).re : ℂ) := by
  rw [← bandlimited_average_transfer h hζ a w hd hw, ← reflection_average, Finset.sum_add_distrib,
    map_div₀, map_natCast, map_sum]
  ring

/-- Time-domain dihedral averaging of sampled `M = 3` signals agrees with continuous `O(2)` Haar averaging. -/
theorem sampled_dihedral_average_transfer {d L : ℕ} (h : d * 3 < L) (hL : 6 < L)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L) (x : Fin 7 → ℝ) (w : List (Fin 7))
    (hd : w.length ≤ d) :
    (∑ j ∈ Finset.range L,
      ((w.map (fun i => sampledCoefficient ζ
          (sampleShift (show 0 < L by omega) j (sampleFourier (L := L) ζ x)) (harmonicNumber i))).prod +
       (w.map (fun i => sampledCoefficient ζ
          (sampleReflect (show 0 < L by omega) (sampleShift (show 0 < L by omega) j (sampleFourier (L := L) ζ x)))
          (harmonicNumber i))).prod)) / (2 * L) =
    ((∫ z : Circle, spectralWord (rotatedSpectrum (z : ℂ) (spectrum x))
        (w.map harmonicNumber) ∂circleHaar).re : ℂ) := by
  have hinv : IsPrimitiveRoot ζ⁻¹ L := hζ.inv
  have h1 (j : ℕ) :
      (w.map (fun i => sampledCoefficient ζ
        (sampleShift (show 0 < L by omega) j (sampleFourier (L := L) ζ x)) (harmonicNumber i))).prod =
      spectralWord (rotatedSpectrum ((ζ⁻¹) ^ j) (spectrum x)) (w.map harmonicNumber) := by
    simp only [spectralWord, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [sampledCoefficient_shift hL hζ j x i, zpow_neg, zpow_natCast, ← inv_pow]
  have h2 (j : ℕ) :
      (w.map (fun i => sampledCoefficient ζ
        (sampleReflect (show 0 < L by omega) (sampleShift (show 0 < L by omega) j (sampleFourier (L := L) ζ x)))
        (harmonicNumber i))).prod =
      (starRingEnd ℂ) (spectralWord (rotatedSpectrum ((ζ⁻¹) ^ j) (spectrum x))
        (w.map harmonicNumber)) := by
    rw [← reflected_word]
    simp only [spectralWord, List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro i _
    rw [sampledCoefficient_reflect_shift hL hζ j x i, zpow_neg, zpow_natCast, ← inv_pow]
  simp_rw [h1, h2]
  refine dihedral_average_transfer h hinv (spectrum x) (w.map harmonicNumber)
    (by simpa using hd) ?_
  intro k hk
  rcases List.mem_map.mp hk with ⟨i, _, rfl⟩
  have hi : i.val < 7 := i.isLt
  unfold harmonicNumber
  rw [abs_le]
  omega

end Tier1B.Band

namespace Tier1B.Band
open Matrix MvPolynomial
open scoped Matrix BigOperators

/-- DC, its square and the three harmonic powers generate a symmetric six by six moment block. -/
private def harmonicFeatures {R : Type*} [CommRing R] (x : Fin 7 → R) : Fin 6 → R :=
  ![1, x 0, (x 0)^2, (x 1)^2 + (x 2)^2, (x 3)^2 + (x 4)^2, (x 5)^2 + (x 6)^2]

private def readGram {R : Type*} [CommRing R] (y : Fin 25 → R) : Matrix (Fin 6) (Fin 6) R :=
  !![1, y 0, y 4, y 3, y 2, y 1;
    y 0, y 4, y 10, y 9, y 7, y 5;
    y 4, y 10, y 24, y 23, y 20, y 15;
    y 3, y 9, y 23, y 22, y 19, y 13;
    y 2, y 7, y 20, y 19, y 18, y 12;
    y 1, y 5, y 15, y 13, y 12, y 11]

private theorem map_readGram {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (y : Fin 25 → R) : (readGram y).map f = readGram (fun i => f (y i)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [readGram]

private theorem readGram_average {R : Type*} [CommRing R] (w : Fin 3 → R) (h : ∑ k, w k = 1)
    (y : Fin 3 → Fin 25 → R) (i j : Fin 6) :
    readGram (fun t => ∑ k, w k * y k t) i j = ∑ k, w k * readGram (y k) i j := by
  fin_cases i <;> fin_cases j <;> first | rfl | simpa [readGram] using h.symm

private theorem readGram_single {R : Type*} [CommRing R] (x : Fin 7 → R) (i j : Fin 6) :
    readGram (fun k => single (oRows k) x) i j = harmonicFeatures x i * harmonicFeatures x j := by
  fin_cases i <;> fin_cases j <;>
    simp [readGram, harmonicFeatures, oRows, single, wordVal, cxMul, mode, Matrix.cons_val] <;> ring

private theorem readGram_model {R : Type*} [CommRing R] (θ : Fin 23 → R) :
    readGram (fun i => moment θ (oRows i)) =
      Tier1.weightedGram (weight θ) (fun k => harmonicFeatures (signal θ k)) := by
  have hw : ∑ k, weight θ k = 1 := by simp [weight, Fin.sum_univ_succ]
  ext i j
  unfold moment
  rw [readGram_average _ hw (fun k i => single (oRows i) (signal θ k))]
  simp only [readGram_single, Tier1.weightedGram_apply, Tier1.weightedC, mul_assoc]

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

private def outputJet (q : Fin 25 → ℚ) (j k : Fin 25) : DualNumber ℚ :=
  ⟨q k, if k = j then 1 else 0⟩

private theorem outputJet_snd (q : Fin 25 → ℚ) (j : Fin 25) (f : MvPolynomial (Fin 25) ℚ) :
    (aeval (outputJet q j) f).snd = aeval q (pderiv j f) := by
  have hf (p : MvPolynomial (Fin 25) ℚ) : (aeval (outputJet q j) p).fst = aeval q p :=
    comp_aeval_apply (outputJet q j) (TrivSqZeroExt.fstHom ℚ ℚ ℚ) p
  induction f using MvPolynomial.induction_on with
  | C r => simp [TrivSqZeroExt.algebraMap_eq_inl']
  | add p t hp ht => simp [hp, ht]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i; simp [hf, outputJet, hp, mul_comm, add_comm]
    · simp [hf, outputJet, hp, hi, mul_comm]


private def borderLeft (i : Fin 6) : Fin 4 → Fin 6 :=
  ![0,1,2, ![3,3,3,4,4,5] i]
private def borderRight (i : Fin 6) : Fin 4 → Fin 6 :=
  ![0,1,2, ![3,4,5,4,5,5] i]
private def powerRows : Fin 6 → Fin 25 := ![22,19,13,18,12,11]

/-- The six lower right Schur borders, written without inversion. -/
noncomputable def gramEquation (i : Fin 6) : MvPolynomial (Fin 25) ℚ :=
  ((readGram (X : Fin 25 → MvPolynomial (Fin 25) ℚ)).submatrix (borderLeft i) (borderRight i)).det

private theorem eval_gramEquation {R : Type*} [CommRing R] [Algebra ℚ R] (i : Fin 6)
    (y : Fin 25 → R) : aeval y (gramEquation i) =
    ((readGram y).submatrix (borderLeft i) (borderRight i)).det := by
  rw [gramEquation, AlgHom.map_det]
  apply congrArg Matrix.det
  change ((readGram (X : Fin 25 → MvPolynomial (Fin 25) ℚ)).map (aeval y).toRingHom).submatrix
    (borderLeft i) (borderRight i) = (readGram y).submatrix (borderLeft i) (borderRight i)
  have hy : (fun i : Fin 25 => (aeval y).toRingHom (X i : MvPolynomial (Fin 25) ℚ)) = y :=
    funext fun i => aeval_X y i
  rw [map_readGram, hy]

private def probe : Fin 23 → ℚ :=
  ![-1,0,0,0,0,0,0, 0,0,0,0,0,0,0, 1,0,0,0,0,0,0, 1/3,1/3]

private def probeOutput : Fin 25 → ℚ :=
  ![0, 0, 0, 0, 2/3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2/3]

set_option maxRecDepth 8000 in
private theorem probe_output : (fun i => moment probe (oRows i)) = probeOutput := by
  funext i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 18000 in
private theorem small_border_tangent (i j : Fin 6) :
    (detSmall 4 ((readGram (outputJet probeOutput (powerRows j))).submatrix
      (borderLeft i) (borderRight i))).snd = (if i = j then 4/27 else 0) := by
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- Output gradients, after substituting the original model. -/
private noncomputable def normals : Matrix (Fin 6) (Fin 25) ParameterPoly :=
  fun i j => aeval (fun i => polys (oRows i)) (pderiv j (gramEquation i))

private theorem map_normals_probe (i j : Fin 6) :
    aeval probe (normals i (powerRows j)) = if i = j then 4/27 else 0 := by
  change aeval probe (aeval (fun i => polys (oRows i)) _) = _
  rw [comp_aeval_apply (fun i => polys (oRows i)) (aeval probe)]
  simp only [aeval_polys, probe_output]
  rw [← outputJet_snd, eval_gramEquation, ← detSmall_eq]
  exact small_border_tangent _ _

private theorem normal_det_ne_zero : (normals.submatrix id powerRows).det ≠ 0 := by
  intro hz
  have he := congrArg (aeval probe) hz
  rw [map_zero, AlgHom.map_det] at he
  have h : (aeval probe).mapMatrix (normals.submatrix id powerRows) =
      (4/27 : ℚ) • (1 : Matrix (Fin 6) (Fin 6) ℚ) := by
    ext i j
    simpa [Matrix.smul_apply, Matrix.one_apply] using map_normals_probe i j
  rw [h, Matrix.det_smul, Matrix.det_one] at he
  norm_num at he


theorem gramEquations_zero {R : Type*} [CommRing R] [Algebra ℚ R] (θ : Fin 23 → R) (i : Fin 6) :
    aeval (fun j => moment θ (oRows j)) (gramEquation i) = 0 := by
  rw [eval_gramEquation, readGram_model]
  apply Tier1.gram_minor

private theorem normals_mul_o : normals * formalJacobian oRows = 0 := by
  apply Matrix.ext
  intro i j
  have hh := congrArg (pderiv j) (gramEquations_zero (R := ParameterPoly) X i)
  simpa only [Tier1.pderiv_substitute, map_zero, normals, polys, formalJacobian, Matrix.mul_apply] using hh

private abbrev K := FractionRing ParameterPoly

private noncomputable def normalK := normals.map (algebraMap ParameterPoly K)

private theorem normalK_minor : (normalK.submatrix id powerRows).det ≠ 0 := by
  let φ := algebraMap ParameterPoly K
  change (φ.mapMatrix (normals.submatrix id powerRows)).det ≠ 0
  rw [← φ.map_det]
  simpa only [map_zero] using (IsFractionRing.injective ParameterPoly K).ne normal_det_ne_zero

private theorem normalK_full : 6 ≤ normalK.rank := by
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr normalK_minor))
  simpa only [hr, Fintype.card_fin] using Tier1.selected_rank_le normalK id powerRows

private theorem normalK_annihilates : normalK * genericJacobian oRows = 0 := by
  unfold normalK genericJacobian
  rw [← Matrix.map_mul, normals_mul_o]
  simp

theorem generic_o_rank_le : (genericJacobian oRows).rank ≤ 19 := by
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero normalK_annihilates
  have hN := normalK_full
  simp only [Fintype.card_fin] at h
  omega

private theorem boundary_prefix (i : Fin 25) : boundaryRows i.castSucc = oRows i := by
  simp [boundaryRows, i.isLt]

theorem generic_boundary_rank_le : (genericJacobian boundaryRows).rank ≤ 20 := by
  let N : Matrix (Fin 6) (Fin 26) K := fun i => Fin.lastCases 0 (normalK i)
  have hn : 6 ≤ N.rank := by
    let sel := fun j : Fin 6 => (powerRows j).castSucc
    have he : N.submatrix id sel = normalK.submatrix id powerRows := by
      ext i j; simp [N, sel, Matrix.submatrix_apply]
    have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (he ▸ normalK_minor)))
    simpa only [hr, Fintype.card_fin] using Tier1.selected_rank_le N id sel
  have he (i : Fin 25) (j : Fin 23) :
      genericJacobian boundaryRows i.castSucc j = genericJacobian oRows i j := by
    simp only [genericJacobian, formalJacobian, Matrix.map_apply, boundary_prefix]
  have annih : N * genericJacobian boundaryRows = 0 := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simpa only [N, Fin.lastCases_castSucc, Fin.lastCases_last, zero_mul, add_zero, he] using
      (congrFun (congrFun normalK_annihilates i) j : (∑ x, normalK i x * genericJacobian oRows x j) = 0)
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero annih
  simp only [Fintype.card_fin] at h
  omega

theorem o_rank_everywhere {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 23 → F) :
    (jacobianAt oRows θ).rank ≤ 19 :=
  (Tier1B.D6.rank_specialization_le (formalJacobian oRows) (aeval θ).toRingHom).trans generic_o_rank_le

theorem boundary_rank_everywhere {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 23 → F) :
    (jacobianAt boundaryRows θ).rank ≤ 20 :=
  (Tier1B.D6.rank_specialization_le (formalJacobian boundaryRows) (aeval θ).toRingHom).trans generic_boundary_rank_le

end Tier1B.Band

namespace Tier1B.Band
open MvPolynomial Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Tangents of the three independent rotations in the full Cartesian signal space. -/
private def velocity {R : Type*} [CommRing R] (θ : Fin 23 → R) (k : Fin 3) : Fin 23 → R :=
  ![0, (if k = 0 then -1 * θ 2 else 0), (if k = 0 then 1 * θ 1 else 0), (if k = 0 then -2 * θ 4 else 0), (if k = 0 then 2 * θ 3 else 0), (if k = 0 then -3 * θ 6 else 0), (if k = 0 then 3 * θ 5 else 0),
    0, (if k = 1 then -1 * θ 9 else 0), (if k = 1 then 1 * θ 8 else 0), (if k = 1 then -2 * θ 11 else 0), (if k = 1 then 2 * θ 10 else 0), (if k = 1 then -3 * θ 13 else 0), (if k = 1 then 3 * θ 12 else 0),
    0, (if k = 2 then -1 * θ 16 else 0), (if k = 2 then 1 * θ 15 else 0), (if k = 2 then -2 * θ 18 else 0), (if k = 2 then 2 * θ 17 else 0), (if k = 2 then -3 * θ 20 else 0), (if k = 2 then 3 * θ 19 else 0),0,0]

private def spin (k : Fin 3) : Derivation ℚ ParameterPoly ParameterPoly :=
  mkDerivation ℚ (velocity X k)

private theorem spin_apply (k : Fin 3) (p : ParameterPoly) :
    spin k p = ∑ j, velocity X k j * pderiv j p := by
  have sumD (D : Fin 23 → Derivation ℚ ParameterPoly ParameterPoly) (s : Finset (Fin 23))
      (x : ParameterPoly) : (∑ j ∈ s, D j) x = ∑ j ∈ s, D j x := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, Derivation.add_apply, ih]
  have h : spin k = ∑ j : Fin 23, (velocity (X : Fin 23 → ParameterPoly) k j) •
      (pderiv j : Derivation ℚ ParameterPoly ParameterPoly) := by
    apply derivation_ext
    intro j
    simp [spin, mkDerivation_X, sumD, Pi.single_apply, Derivation.smul_apply]
  rw [h, sumD]
  simp [Derivation.smul_apply]

private theorem spin_weight (k b : Fin 3) : spin k (weight X b) = 0 := by
  fin_cases b <;> simp [weight, spin, mkDerivation_X, velocity]

private theorem spin_mode (k b : Fin 3) (n : ℤ) (hn : -3 ≤ n ∧ n ≤ 3) :
    let z := mode (signal (X : Fin 23 → ParameterPoly) b) n
    let c : ParameterPoly := if k = b then (n : ParameterPoly) else 0
    spin k z.1 = -c*z.2 ∧ spin k z.2 = c*z.1 := by
  obtain ⟨hn,hn'⟩ := hn
  interval_cases n <;> fin_cases b <;>
    simp [mode, signal, signalIndex, spin, mkDerivation_X, velocity, Matrix.cons_val] <;>
    split_ifs <;> simp_all

private theorem spin_word (k b : Fin 3) (w : List ℤ) (hw : ∀ n ∈ w, -3 ≤ n ∧ n ≤ 3) :
    let z := wordVal (signal (X : Fin 23 → ParameterPoly) b) w
    let c : ParameterPoly := if k = b then (w.sum : ParameterPoly) else 0
    spin k z.1 = -c*z.2 ∧ spin k z.2 = c*z.1 := by
  induction w with
  | nil => simp [wordVal]
  | cons n w ih =>
    obtain ⟨hr,hi⟩ := ih (fun t ht => hw t (by simp [ht]))
    obtain ⟨mr,mi⟩ := spin_mode k b n (hw n (by simp))
    dsimp only at hr hi mr mi ⊢
    simp only [wordVal,cxMul,map_sub,map_add,Derivation.leibniz,smul_eq_mul,hr,hi,mr,mi,
      List.sum_cons,Int.cast_add]
    split_ifs <;> constructor <;> ring

private theorem so_word_character (i : Fin 31) :
    (soRows i).1.sum = 0 ∧ ∀ n ∈ (soRows i).1, -3 ≤ n ∧ n ≤ 3 := by
  fin_cases i <;> simp [soRows]

private theorem spin_single (k b : Fin 3) (i : Fin 31) :
    spin k (single (soRows i) (signal X b)) = 0 := by
  obtain ⟨hz,hw⟩ := so_word_character i
  have hh := spin_word k b (soRows i).1 hw
  dsimp only at hh
  simp only [hz, Int.cast_zero, ite_self, neg_zero, zero_mul] at hh
  unfold single
  split <;> first | exact hh.1 | exact hh.2

private def rotationTangents : Matrix (Fin 23) (Fin 3) ParameterPoly := fun i k => velocity X k i

private theorem so2_kernel : formalJacobian soRows * rotationTangents = 0 := by
  apply Matrix.ext
  intro i k
  have h : spin k (polys (soRows i)) = 0 := by
    simp only [polys,moment,map_sum,Derivation.leibniz,spin_weight,spin_single,smul_zero,
      add_zero,Finset.sum_const_zero]
  simpa only [Matrix.mul_apply, formalJacobian,rotationTangents,Matrix.zero_apply,
    mul_comm _ (velocity X k _)] using (spin_apply k (polys (soRows i))).symm.trans h

/-- Even before fixing the absolute phases, the three rotation tangents bound the continuous rank. -/
theorem so2_full_rank_le : (genericJacobian soRows).rank ≤ 20 := by
  let φ := algebraMap ParameterPoly (FractionRing ParameterPoly)
  let pick : Fin 3 → Fin 23 := ![2,9,16]
  have hdet : (rotationTangents.submatrix pick id).det ≠ 0 := by
    simp [rotationTangents, pick, velocity, Matrix.det_fin_three, X_ne_zero]
  have hg : ((rotationTangents.map φ).submatrix pick id).det ≠ 0 := by
    change (φ.mapMatrix (rotationTangents.submatrix pick id)).det ≠ 0
    rw [← φ.map_det]
    simpa only [map_zero] using (IsFractionRing.injective ParameterPoly (FractionRing ParameterPoly)).ne hdet
  have hr := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg))
  have hs := Tier1.selected_rank_le (rotationTangents.map φ) pick id
  have hk : (formalJacobian soRows).map φ * rotationTangents.map φ = 0 := by
    rw [← Matrix.map_mul, so2_kernel]
    simp
  have h := Matrix.rank_add_rank_le_card_of_mul_eq_zero hk
  change ((formalJacobian soRows).map φ).rank ≤ 20
  simp only [Fintype.card_fin] at hr h
  omega

end
end Tier1B.Band

namespace Tier1B.Band
open MvPolynomial
open scoped Matrix
/-- A single selected determinant witnesses the lower bound at the real point and the generic point. -/
structure MinorWitness {F : Type*} [Field F] {m p n : ℕ}
    (W : Matrix (Fin m) (Fin p) ℝ) (G : Matrix (Fin m) (Fin p) F)
    (rows : Fin n → Fin m) (cols : Fin n → Fin p) : Prop where
  real_minor : (W.submatrix rows cols).det ≠ 0
  generic_minor : (G.submatrix rows cols).det ≠ 0

private theorem selected_det_rank {F : Type*} [Field F] {m p n : ℕ}
    (J : Matrix (Fin m) (Fin p) F) (r : Fin n → Fin m) (c : Fin n → Fin p)
    (hd : (J.submatrix r c).det ≠ 0) : n ≤ J.rank := by
  have hf := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  simpa only [hf, Fintype.card_fin] using Tier1.selected_rank_le J r c

variable {F : Type*} [Field F] {m p n : ℕ}
  {W : Matrix (Fin m) (Fin p) ℝ} {G : Matrix (Fin m) (Fin p) F}
  {r : Fin n → Fin m} {c : Fin n → Fin p}

theorem MinorWitness.real_rank (h : MinorWitness W G r c) : n ≤ W.rank :=
  selected_det_rank _ _ _ h.real_minor

theorem MinorWitness.generic_rank (h : MinorWitness W G r c) : n ≤ G.rank :=
  selected_det_rank _ _ _ h.generic_minor

/-- Certify a polynomial Jacobian with a selected, denominator-cleared integer matrix. -/
private theorem certify_polynomial_minor {m p n : ℕ}
    (M : Matrix (Fin m) (Fin p) (MvPolynomial (Fin p) ℚ)) (θ : Fin p → ℚ)
    (rows : Fin n → Fin m) (cols : Fin n → Fin p)
    (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin n) (Fin n) (ZMod 101))
    (hs : A.map (Int.cast : ℤ → ℚ) = (6 : ℚ) • (M.map (aeval θ)).submatrix rows cols)
    (hi : A.map (Int.cast : ℤ → ZMod 101) * B = 1) :
    MinorWitness (M.map (aeval (fun j => (θ j : ℝ))))
      (M.map (algebraMap _ (FractionRing (MvPolynomial (Fin p) ℚ)))) rows cols := by
  let D := (M.submatrix rows cols).det
  have hi' := Tier1.integer_det_ne_zero A B hi
  have hq : (A.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
    rw [show (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) from
      ((Int.castRingHom ℚ).map_det A).symm]
    exact_mod_cast hi'
  rw [hs, Matrix.det_smul] at hq
  have hθ : aeval θ D ≠ 0 := by
    change aeval θ (M.submatrix rows cols).det ≠ 0
    rw [(aeval θ).map_det]
    exact right_ne_zero_of_mul hq
  constructor
  · have hcast : (Algebra.ofId ℚ ℝ) (aeval θ D) = aeval (fun j => (θ j : ℝ)) D :=
      comp_aeval_apply θ (Algebra.ofId ℚ ℝ) D
    have hn := (map_ne_zero (Algebra.ofId ℚ ℝ)).mpr hθ
    rw [hcast] at hn
    change aeval (fun j => (θ j : ℝ)) (M.submatrix rows cols).det ≠ 0 at hn
    rw [(aeval (fun j => (θ j : ℝ))).map_det] at hn
    exact hn
  · have hp : D ≠ 0 := fun h => hθ (h ▸ map_zero _)
    let φ := algebraMap (MvPolynomial (Fin p) ℚ) (FractionRing (MvPolynomial (Fin p) ℚ))
    change (φ.mapMatrix (M.submatrix rows cols)).det ≠ 0
    rw [← φ.map_det]
    change φ D ≠ 0
    simpa only [map_zero] using (IsFractionRing.injective _ (FractionRing (MvPolynomial (Fin p) ℚ))).ne hp

/-- Once the generic upper bound matches, the certified minor defines a real principal
open set containing the witness, with exactly this rank at every point of the set. -/
theorem MinorWitness.exact_on_locus {m p n : ℕ}
    {M : Matrix (Fin m) (Fin p) (MvPolynomial (Fin p) ℚ)} {x₀ : Fin p → ℝ}
    {rows : Fin n → Fin m} {cols : Fin n → Fin p}
    (h : MinorWitness (M.map (aeval x₀))
      (M.map (algebraMap _ (FractionRing (MvPolynomial (Fin p) ℚ)))) rows cols)
    (hupper : (M.map (algebraMap _ (FractionRing (MvPolynomial (Fin p) ℚ)))).rank ≤ n) :
    aeval x₀ (M.submatrix rows cols).det ≠ 0 ∧
      ∀ x : Fin p → ℝ, aeval x (M.submatrix rows cols).det ≠ 0 → (M.map (aeval x)).rank = n := by
  constructor
  · rw [(aeval x₀).map_det]
    exact h.real_minor
  · intro x hx
    rw [(aeval x).map_det] at hx
    exact le_antisymm ((Tier1B.D6.rank_specialization_le M (aeval x).toRingHom).trans hupper) (selected_det_rank _ rows cols hx)

def o2PickRow : Fin 19 → Fin 25 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21]

def o2PickCol : Fin 19 → Fin 23 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22]

private def o2A : Matrix (Fin 19) (Fin 19) ℤ := fun i j =>
  witnessCleared (oRows (o2PickRow i)) (id (o2PickCol j))

private def o2Residues : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  ![![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 95],
    ![0, 0, 0, 0, 0, 50, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 96, 18],
    ![0, 0, 0, 26, 4, 0, 0, 0, 0, 4, 80, 0, 0, 0, 0, 55, 84, 0, 2],
    ![0, 44, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 37],
    ![14, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 100],
    ![100, 0, 0, 0, 0, 47, 15, 0, 0, 0, 0, 66, 64, 0, 0, 0, 0, 56, 16],
    ![0, 40, 67, 45, 97, 84, 0, 55, 4, 16, 57, 20, 0, 78, 12, 31, 84, 63, 9],
    ![72, 0, 0, 81, 28, 0, 95, 0, 0, 32, 34, 0, 91, 0, 0, 91, 49, 0, 36],
    ![0, 67, 88, 80, 0, 0, 0, 40, 93, 99, 0, 0, 0, 25, 29, 29, 0, 0, 1],
    ![80, 5, 0, 0, 0, 0, 99, 17, 0, 0, 0, 0, 29, 98, 0, 0, 0, 0, 36],
    ![46, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 11],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 56, 14],
    ![0, 0, 0, 75, 97, 65, 0, 0, 0, 30, 95, 51, 0, 0, 0, 96, 75, 84, 56],
    ![0, 57, 0, 0, 0, 61, 0, 98, 0, 0, 0, 17, 0, 49, 0, 0, 0, 19, 98],
    ![0, 48, 17, 43, 19, 95, 0, 34, 86, 90, 80, 100, 0, 75, 73, 25, 66, 21, 52],
    ![87, 0, 0, 0, 0, 26, 38, 0, 0, 0, 0, 23, 41, 0, 0, 0, 0, 100, 87],
    ![72, 78, 65, 12, 73, 83, 45, 36, 32, 27, 52, 59, 63, 96, 7, 77, 49, 62, 47],
    ![0, 41, 39, 0, 0, 43, 0, 76, 94, 0, 0, 81, 0, 79, 87, 0, 0, 4, 26],
    ![30, 65, 10, 55, 0, 0, 99, 17, 37, 85, 0, 0, 47, 23, 59, 59, 0, 0, 15]]

private def o2Inv : Matrix (Fin 19) (Fin 19) (ZMod 101) :=
  ![![53, 93, 0, 0, 53, 54, 0, 0, 0, 0, 44, 73, 0, 0, 0, 82, 0, 0, 0],
    ![58, 69, 0, 82, 32, 56, 0, 0, 0, 98, 78, 70, 0, 100, 0, 26, 0, 0, 0],
    ![97, 95, 77, 34, 5, 25, 51, 43, 94, 91, 86, 42, 13, 10, 100, 88, 55, 85, 73],
    ![38, 70, 80, 67, 6, 84, 10, 35, 16, 13, 2, 69, 26, 44, 53, 87, 52, 61, 15],
    ![4, 44, 79, 19, 41, 93, 36, 93, 98, 67, 17, 18, 22, 17, 9, 0, 66, 58, 54],
    ![82, 8, 0, 0, 7, 83, 0, 0, 0, 0, 62, 78, 0, 0, 0, 88, 0, 0, 0],
    ![52, 32, 0, 0, 78, 87, 0, 0, 0, 0, 77, 11, 0, 0, 0, 76, 0, 0, 0],
    ![15, 11, 0, 90, 85, 0, 0, 0, 0, 100, 51, 32, 0, 83, 0, 82, 0, 0, 0],
    ![4, 23, 28, 72, 62, 68, 68, 95, 24, 48, 19, 3, 61, 18, 76, 81, 60, 86, 34],
    ![48, 86, 35, 6, 68, 77, 67, 43, 8, 50, 93, 99, 51, 63, 10, 78, 74, 98, 65],
    ![59, 93, 18, 30, 82, 85, 32, 63, 40, 48, 8, 100, 44, 12, 50, 72, 67, 86, 22],
    ![29, 8, 0, 0, 67, 28, 0, 0, 0, 0, 51, 18, 0, 0, 0, 11, 0, 0, 0],
    ![82, 47, 0, 0, 38, 11, 0, 0, 0, 0, 28, 13, 0, 0, 0, 99, 0, 0, 0],
    ![26, 84, 0, 7, 48, 50, 0, 0, 0, 90, 19, 5, 0, 31, 0, 17, 0, 0, 0],
    ![54, 98, 49, 55, 49, 90, 72, 29, 19, 45, 46, 24, 49, 21, 53, 59, 15, 35, 6],
    ![44, 63, 71, 96, 59, 8, 79, 3, 28, 78, 61, 11, 97, 39, 24, 91, 62, 29, 41],
    ![17, 74, 12, 67, 4, 41, 12, 59, 49, 86, 14, 22, 55, 43, 42, 94, 58, 76, 97],
    ![94, 90, 0, 0, 36, 43, 0, 0, 0, 0, 30, 72, 0, 0, 0, 30, 0, 0, 0],
    ![67, 16, 0, 0, 37, 94, 0, 0, 0, 0, 47, 56, 0, 0, 0, 38, 0, 0, 0]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem o2ModularInverse :
    o2A.map (Int.cast : ℤ → ZMod 101) * o2Inv = 1 := by
  have he : o2A.map (Int.cast : ℤ → ZMod 101) = o2Residues := by
    apply Matrix.ext
    intro i
    fin_cases i <;> decide +kernel
  rw [he]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

def so2SlicePickRow : Fin 20 → Fin 31 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

def so2SlicePickCol : Fin 20 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def so2SliceA : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  witnessCleared (soRows (so2SlicePickRow i)) (sliceCol (so2SlicePickCol j))

private def so2SliceResidues : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 89, 95],
    ![0, 0, 0, 0, 50, 18, 0, 0, 0, 0, 84, 72, 0, 0, 0, 0, 96, 6, 68, 18],
    ![0, 0, 26, 4, 0, 0, 0, 0, 4, 80, 0, 0, 0, 0, 55, 84, 0, 0, 48, 2],
    ![0, 44, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 18, 37],
    ![14, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 10, 100],
    ![100, 0, 0, 0, 47, 25, 15, 0, 0, 0, 66, 71, 64, 0, 0, 0, 56, 54, 18, 16],
    ![0, 40, 45, 97, 84, 44, 0, 55, 16, 57, 20, 97, 0, 78, 31, 84, 63, 65, 3, 9],
    ![0, 34, 4, 45, 44, 17, 0, 97, 44, 16, 97, 81, 0, 89, 17, 31, 65, 38, 9, 47],
    ![72, 0, 81, 28, 0, 0, 95, 0, 32, 34, 0, 0, 91, 0, 91, 49, 0, 0, 73, 36],
    ![0, 67, 80, 0, 0, 0, 0, 40, 99, 0, 0, 0, 0, 25, 29, 0, 0, 0, 86, 1],
    ![0, 13, 0, 21, 0, 0, 0, 8, 0, 2, 0, 0, 0, 72, 0, 72, 0, 0, 54, 23],
    ![80, 5, 0, 0, 0, 0, 99, 17, 0, 0, 0, 0, 29, 98, 0, 0, 0, 0, 10, 36],
    ![46, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 7, 11],
    ![0, 0, 0, 0, 1, 65, 0, 0, 0, 0, 48, 70, 0, 0, 0, 0, 56, 54, 36, 14],
    ![0, 0, 75, 97, 65, 84, 0, 0, 30, 95, 51, 87, 0, 0, 96, 75, 84, 81, 62, 56],
    ![0, 57, 0, 0, 61, 26, 0, 98, 0, 0, 17, 29, 0, 49, 0, 0, 19, 58, 67, 98],
    ![0, 48, 43, 19, 95, 33, 0, 34, 90, 80, 100, 93, 0, 75, 25, 66, 21, 47, 15, 52],
    ![0, 17, 82, 43, 33, 6, 0, 86, 21, 90, 93, 1, 0, 73, 35, 25, 47, 80, 75, 7],
    ![87, 0, 0, 0, 26, 74, 38, 0, 0, 0, 23, 63, 41, 0, 0, 0, 100, 82, 44, 87],
    ![72, 78, 12, 73, 83, 5, 45, 36, 27, 52, 59, 69, 63, 96, 77, 49, 62, 80, 72, 47]]

private def so2SliceInv : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![5, 21, 19, 99, 53, 73, 44, 55, 82, 18, 36, 55, 54, 66, 17, 50, 11, 35, 85, 47],
    ![77, 47, 3, 87, 32, 59, 92, 14, 98, 56, 11, 11, 53, 37, 8, 76, 23, 64, 69, 34],
    ![93, 86, 66, 38, 66, 42, 26, 20, 36, 37, 35, 39, 59, 47, 2, 38, 87, 64, 43, 84],
    ![35, 43, 32, 28, 55, 26, 43, 34, 73, 62, 24, 62, 39, 63, 12, 49, 43, 74, 25, 11],
    ![63, 50, 14, 95, 49, 33, 18, 91, 86, 68, 11, 47, 96, 29, 13, 29, 76, 60, 48, 86],
    ![26, 62, 0, 74, 18, 88, 69, 11, 14, 47, 26, 21, 79, 45, 4, 46, 1, 42, 70, 41],
    ![57, 90, 38, 97, 78, 24, 88, 9, 63, 36, 72, 9, 97, 98, 34, 100, 22, 70, 82, 94],
    ![2, 42, 83, 60, 85, 83, 54, 17, 18, 68, 35, 16, 100, 28, 53, 25, 64, 20, 26, 99],
    ![96, 93, 87, 31, 42, 33, 3, 94, 70, 77, 27, 41, 100, 89, 13, 30, 72, 76, 13, 96],
    ![46, 1, 52, 14, 53, 43, 87, 55, 20, 38, 47, 93, 41, 11, 93, 39, 75, 70, 9, 6],
    ![77, 96, 23, 73, 37, 64, 70, 30, 40, 72, 60, 79, 10, 40, 61, 63, 21, 8, 51, 83],
    ![4, 21, 42, 52, 35, 10, 99, 73, 36, 45, 87, 100, 69, 42, 17, 66, 88, 90, 59, 38],
    ![66, 23, 40, 33, 38, 51, 82, 52, 61, 6, 12, 52, 65, 78, 73, 84, 71, 79, 100, 83],
    ![82, 67, 62, 43, 48, 11, 16, 20, 39, 80, 59, 9, 41, 30, 98, 40, 4, 77, 64, 63],
    ![90, 76, 4, 74, 92, 44, 50, 44, 18, 79, 6, 51, 30, 31, 17, 94, 67, 33, 44, 0],
    ![98, 47, 45, 18, 87, 27, 66, 88, 36, 56, 48, 75, 88, 96, 80, 23, 74, 90, 78, 70],
    ![45, 49, 83, 85, 92, 35, 57, 5, 53, 93, 2, 42, 27, 19, 72, 64, 73, 62, 1, 42],
    ![46, 54, 12, 99, 13, 54, 17, 46, 34, 26, 67, 60, 25, 46, 31, 73, 49, 89, 43, 38],
    ![77, 65, 60, 100, 0, 60, 22, 78, 41, 9, 18, 78, 5, 47, 59, 25, 56, 68, 52, 74],
    ![67, 16, 0, 0, 37, 94, 0, 0, 0, 0, 0, 0, 47, 56, 0, 0, 0, 0, 38, 0]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem so2SliceModularInverse :
    so2SliceA.map (Int.cast : ℤ → ZMod 101) * so2SliceInv = 1 := by
  have he : so2SliceA.map (Int.cast : ℤ → ZMod 101) = so2SliceResidues := by
    apply Matrix.ext
    intro i
    fin_cases i <;> decide +kernel
  rw [he]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

def d12PickRow : Fin 20 → Fin 26 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 25]

def d12PickCol : Fin 20 → Fin 23 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 19, 22]

private def d12A : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  witnessCleared (boundaryRows (d12PickRow i)) (id (d12PickCol j))

private def d12Residues : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![1, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 95],
    ![0, 0, 0, 0, 0, 50, 18, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 96, 18],
    ![0, 0, 0, 26, 4, 0, 0, 0, 0, 0, 4, 80, 0, 0, 0, 0, 55, 84, 0, 2],
    ![0, 44, 0, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 37],
    ![14, 0, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 100],
    ![100, 0, 0, 0, 0, 47, 25, 15, 0, 0, 0, 0, 66, 64, 0, 0, 0, 0, 56, 16],
    ![0, 40, 67, 45, 97, 84, 44, 0, 55, 4, 16, 57, 20, 0, 78, 12, 31, 84, 63, 9],
    ![72, 0, 0, 81, 28, 0, 0, 95, 0, 0, 32, 34, 0, 91, 0, 0, 91, 49, 0, 36],
    ![0, 67, 88, 80, 0, 0, 0, 0, 40, 93, 99, 0, 0, 0, 25, 29, 29, 0, 0, 1],
    ![80, 5, 0, 0, 0, 0, 0, 99, 17, 0, 0, 0, 0, 29, 98, 0, 0, 0, 0, 36],
    ![46, 0, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 11],
    ![0, 0, 0, 0, 0, 1, 65, 0, 0, 0, 0, 0, 48, 0, 0, 0, 0, 0, 56, 14],
    ![0, 0, 0, 75, 97, 65, 84, 0, 0, 0, 30, 95, 51, 0, 0, 0, 96, 75, 84, 56],
    ![0, 57, 0, 0, 0, 61, 26, 0, 98, 0, 0, 0, 17, 0, 49, 0, 0, 0, 19, 98],
    ![0, 48, 17, 43, 19, 95, 33, 0, 34, 86, 90, 80, 100, 0, 75, 73, 25, 66, 21, 52],
    ![87, 0, 0, 0, 0, 26, 74, 38, 0, 0, 0, 0, 23, 41, 0, 0, 0, 0, 100, 87],
    ![72, 78, 65, 12, 73, 83, 5, 45, 36, 32, 27, 52, 59, 63, 96, 7, 77, 49, 62, 47],
    ![0, 41, 39, 0, 0, 43, 0, 0, 76, 94, 0, 0, 81, 0, 79, 87, 0, 0, 4, 26],
    ![30, 65, 10, 55, 0, 0, 0, 99, 17, 37, 85, 0, 0, 47, 23, 59, 59, 0, 0, 15],
    ![0, 0, 0, 0, 0, 22, 56, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 0, 96, 54]]

private def d12Inv : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![53, 93, 0, 0, 53, 54, 0, 0, 0, 0, 44, 73, 0, 0, 0, 82, 0, 0, 0, 0],
    ![58, 69, 0, 82, 32, 56, 0, 0, 0, 98, 78, 70, 0, 100, 0, 26, 0, 0, 0, 0],
    ![86, 78, 77, 34, 41, 59, 51, 43, 94, 91, 71, 96, 13, 10, 100, 21, 55, 85, 73, 6],
    ![40, 18, 80, 67, 27, 87, 10, 35, 16, 13, 69, 50, 26, 44, 53, 90, 52, 61, 15, 54],
    ![92, 79, 79, 19, 56, 23, 36, 93, 98, 67, 36, 91, 22, 17, 9, 31, 66, 58, 54, 53],
    ![45, 61, 0, 0, 73, 78, 0, 0, 0, 0, 85, 76, 0, 0, 0, 83, 0, 0, 0, 11],
    ![13, 66, 0, 0, 86, 70, 0, 0, 0, 0, 82, 28, 0, 0, 0, 70, 0, 0, 0, 48],
    ![52, 32, 0, 0, 78, 87, 0, 0, 0, 0, 77, 11, 0, 0, 0, 76, 0, 0, 0, 0],
    ![15, 11, 0, 90, 85, 0, 0, 0, 0, 100, 51, 32, 0, 83, 0, 82, 0, 0, 0, 0],
    ![4, 23, 28, 72, 62, 68, 68, 95, 24, 48, 19, 3, 61, 18, 76, 81, 60, 86, 34, 0],
    ![48, 86, 35, 6, 68, 77, 67, 43, 8, 50, 93, 99, 51, 63, 10, 78, 74, 98, 65, 0],
    ![59, 93, 18, 30, 82, 85, 32, 63, 40, 48, 8, 100, 44, 12, 50, 72, 67, 86, 22, 0],
    ![29, 8, 0, 0, 67, 28, 0, 0, 0, 0, 51, 18, 0, 0, 0, 11, 0, 0, 0, 0],
    ![82, 47, 0, 0, 38, 11, 0, 0, 0, 0, 28, 13, 0, 0, 0, 99, 0, 0, 0, 0],
    ![26, 84, 0, 7, 48, 50, 0, 0, 0, 90, 19, 5, 0, 31, 0, 17, 0, 0, 0, 0],
    ![54, 98, 49, 55, 49, 90, 72, 29, 19, 45, 46, 24, 49, 21, 53, 59, 15, 35, 6, 0],
    ![44, 63, 71, 96, 59, 8, 79, 3, 28, 78, 61, 11, 97, 39, 24, 91, 62, 29, 41, 0],
    ![17, 74, 12, 67, 4, 41, 12, 59, 49, 86, 14, 22, 55, 43, 42, 94, 58, 76, 97, 0],
    ![94, 90, 0, 0, 36, 43, 0, 0, 0, 0, 30, 72, 0, 0, 0, 30, 0, 0, 0, 0],
    ![67, 16, 0, 0, 37, 94, 0, 0, 0, 0, 47, 56, 0, 0, 0, 38, 0, 0, 0, 0]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem d12ModularInverse :
    d12A.map (Int.cast : ℤ → ZMod 101) * d12Inv = 1 := by
  have he : d12A.map (Int.cast : ℤ → ZMod 101) = d12Residues := by
    apply Matrix.ext
    intro i
    fin_cases i <;> decide +kernel
  rw [he]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

def d12SlicePickRow : Fin 20 → Fin 26 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 21, 25]

def d12SlicePickCol : Fin 20 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]

private def d12SliceA : Matrix (Fin 20) (Fin 20) ℤ := fun i j =>
  witnessCleared (boundaryRows (d12SlicePickRow i)) (sliceCol (d12SlicePickCol j))

private def d12SliceResidues : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 89, 95],
    ![0, 0, 0, 0, 50, 18, 0, 0, 0, 0, 84, 72, 0, 0, 0, 0, 96, 6, 68, 18],
    ![0, 0, 26, 4, 0, 0, 0, 0, 4, 80, 0, 0, 0, 0, 55, 84, 0, 0, 48, 2],
    ![0, 44, 0, 0, 0, 0, 0, 40, 0, 0, 0, 0, 0, 67, 0, 0, 0, 0, 18, 37],
    ![14, 0, 0, 0, 0, 0, 32, 0, 0, 0, 0, 0, 54, 0, 0, 0, 0, 0, 10, 100],
    ![100, 0, 0, 0, 47, 25, 15, 0, 0, 0, 66, 71, 64, 0, 0, 0, 56, 54, 18, 16],
    ![0, 40, 45, 97, 84, 44, 0, 55, 16, 57, 20, 97, 0, 78, 31, 84, 63, 65, 3, 9],
    ![72, 0, 81, 28, 0, 0, 95, 0, 32, 34, 0, 0, 91, 0, 91, 49, 0, 0, 73, 36],
    ![0, 67, 80, 0, 0, 0, 0, 40, 99, 0, 0, 0, 0, 25, 29, 0, 0, 0, 86, 1],
    ![80, 5, 0, 0, 0, 0, 99, 17, 0, 0, 0, 0, 29, 98, 0, 0, 0, 0, 10, 36],
    ![46, 0, 0, 0, 0, 0, 81, 0, 0, 0, 0, 0, 22, 0, 0, 0, 0, 0, 7, 11],
    ![0, 0, 0, 0, 1, 65, 0, 0, 0, 0, 48, 70, 0, 0, 0, 0, 56, 54, 36, 14],
    ![0, 0, 75, 97, 65, 84, 0, 0, 30, 95, 51, 87, 0, 0, 96, 75, 84, 81, 62, 56],
    ![0, 57, 0, 0, 61, 26, 0, 98, 0, 0, 17, 29, 0, 49, 0, 0, 19, 58, 67, 98],
    ![0, 48, 43, 19, 95, 33, 0, 34, 90, 80, 100, 93, 0, 75, 25, 66, 21, 47, 15, 52],
    ![87, 0, 0, 0, 26, 74, 38, 0, 0, 0, 23, 63, 41, 0, 0, 0, 100, 82, 44, 87],
    ![72, 78, 12, 73, 83, 5, 45, 36, 27, 52, 59, 69, 63, 96, 77, 49, 62, 80, 72, 47],
    ![0, 41, 0, 0, 43, 0, 0, 76, 0, 0, 81, 0, 0, 79, 0, 0, 4, 0, 60, 26],
    ![30, 65, 55, 0, 0, 0, 99, 17, 85, 0, 0, 0, 47, 23, 59, 0, 0, 0, 10, 15],
    ![0, 0, 0, 0, 22, 56, 0, 0, 0, 0, 76, 69, 0, 0, 0, 0, 96, 88, 62, 54]]

private def d12SliceInv : Matrix (Fin 20) (Fin 20) (ZMod 101) :=
  ![![28, 75, 70, 80, 31, 15, 46, 14, 38, 54, 22, 6, 27, 18, 52, 39, 20, 48, 47, 62],
    ![70, 13, 27, 84, 87, 2, 87, 66, 6, 64, 32, 86, 84, 55, 72, 83, 51, 82, 34, 47],
    ![87, 97, 98, 83, 29, 53, 24, 73, 35, 83, 3, 45, 0, 82, 39, 89, 92, 75, 85, 93],
    ![93, 71, 33, 25, 38, 1, 84, 42, 52, 65, 56, 44, 64, 22, 20, 92, 86, 33, 55, 11],
    ![25, 5, 76, 56, 20, 91, 4, 5, 48, 94, 78, 5, 14, 63, 3, 84, 55, 33, 43, 37],
    ![67, 53, 94, 20, 11, 97, 73, 0, 23, 65, 70, 81, 40, 16, 16, 43, 37, 81, 37, 95],
    ![2, 97, 39, 59, 34, 9, 92, 28, 76, 7, 33, 79, 54, 36, 3, 91, 40, 96, 94, 23],
    ![44, 44, 40, 78, 58, 21, 84, 8, 65, 1, 24, 37, 1, 50, 73, 43, 98, 13, 99, 21],
    ![35, 44, 6, 3, 40, 25, 53, 11, 39, 38, 95, 5, 92, 67, 39, 37, 14, 25, 1, 80],
    ![100, 28, 61, 100, 7, 55, 74, 82, 46, 58, 83, 7, 82, 89, 23, 17, 66, 75, 36, 24],
    ![72, 66, 63, 86, 74, 6, 83, 55, 9, 74, 48, 56, 55, 22, 54, 40, 16, 8, 86, 35],
    ![40, 39, 41, 69, 53, 66, 14, 53, 43, 65, 31, 31, 62, 36, 74, 62, 91, 99, 85, 50],
    ![40, 41, 57, 94, 98, 99, 49, 72, 80, 18, 88, 58, 9, 6, 51, 51, 74, 16, 83, 88],
    ![72, 4, 53, 82, 40, 45, 81, 51, 23, 27, 11, 100, 19, 10, 74, 84, 44, 45, 63, 96],
    ![56, 54, 76, 43, 67, 85, 99, 3, 26, 40, 66, 80, 54, 66, 27, 1, 50, 80, 29, 88],
    ![33, 90, 60, 66, 54, 72, 36, 82, 43, 0, 84, 94, 71, 8, 93, 39, 41, 89, 45, 25],
    ![24, 67, 71, 63, 48, 51, 30, 48, 94, 44, 2, 12, 5, 61, 74, 10, 24, 51, 30, 20],
    ![16, 66, 16, 20, 0, 93, 0, 28, 65, 0, 34, 94, 70, 33, 70, 25, 75, 23, 28, 2],
    ![38, 92, 35, 40, 90, 31, 23, 7, 19, 27, 90, 17, 64, 9, 26, 29, 10, 24, 74, 31],
    ![67, 16, 0, 0, 37, 94, 0, 0, 0, 0, 47, 56, 0, 0, 0, 38, 0, 0, 0, 0]]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem d12SliceModularInverse :
    d12SliceA.map (Int.cast : ℤ → ZMod 101) * d12SliceInv = 1 := by
  have he : d12SliceA.map (Int.cast : ℤ → ZMod 101) = d12SliceResidues := by
    apply Matrix.ext
    intro i
    fin_cases i <;> decide +kernel
  rw [he]
  apply Matrix.ext
  intro i
  fin_cases i <;> decide +kernel

private theorem full_selection_source {m n : ℕ} (rows : Fin m → Row)
    (rr : Fin n → Fin m) (cc : Fin n → Fin 23) :
    Matrix.map (fun i j => witnessCleared (rows (rr i)) (cc j)) (Int.cast : ℤ → ℚ) =
      (6 : ℚ) • (jacobianAt rows witness).submatrix rr cc :=
  Matrix.ext (fun i j => congrFun (congrFun (witnessCleared_source rows) (rr i)) (cc j))

private theorem slice_selection_source {m n : ℕ} (rows : Fin m → Row)
    (rr : Fin n → Fin m) (cc : Fin n → Fin 20) :
    Matrix.map (fun i j => witnessCleared (rows (rr i)) (sliceCol (cc j)))
      (Int.cast : ℤ → ℚ) = (6 : ℚ) • (sliceJacobianAt rows sliceWitness).submatrix rr cc := by
  rw [sliceJacobianAt_eq, sliceEmbed_witness]
  exact full_selection_source rows rr (sliceCol ∘ cc)

/-- The real and generic O(2) Jacobians have a nonsingular minor of order 19. -/
theorem o2_certificate : MinorWitness (jacobianAt oRows (fun i => (witness i : ℝ)))
    (genericJacobian oRows) o2PickRow o2PickCol :=
  certify_polynomial_minor (formalJacobian oRows) witness o2PickRow o2PickCol o2A o2Inv
    (full_selection_source _ _ _) o2ModularInverse

/-- The SO(2) phase section has full column rank at both points. -/
theorem so2Slice_certificate : MinorWitness (sliceJacobianAt soRows (fun i => (sliceWitness i : ℝ)))
    (sliceGenericJacobian soRows) so2SlicePickRow so2SlicePickCol :=
  certify_polynomial_minor (sliceFormalJacobian soRows) sliceWitness so2SlicePickRow so2SlicePickCol
    so2SliceA so2SliceInv (slice_selection_source _ _ _) so2SliceModularInverse

/-- The additional real quartic yields a minor of order 20 in all 23 physical parameters. -/
theorem d12_certificate : MinorWitness (jacobianAt boundaryRows (fun i => (witness i : ℝ)))
    (genericJacobian boundaryRows) d12PickRow d12PickCol :=
  certify_polynomial_minor (formalJacobian boundaryRows) witness d12PickRow d12PickCol d12A d12Inv
    (full_selection_source _ _ _) d12ModularInverse

/-- The phase restriction also has a nonsingular minor of order 20 at the alias boundary. -/
theorem d12Slice_certificate : MinorWitness (sliceJacobianAt boundaryRows (fun i => (sliceWitness i : ℝ)))
    (sliceGenericJacobian boundaryRows) d12SlicePickRow d12SlicePickCol :=
  certify_polynomial_minor (sliceFormalJacobian boundaryRows) sliceWitness d12SlicePickRow d12SlicePickCol
    d12SliceA d12SliceInv (slice_selection_source _ _ _) d12SliceModularInverse

/-- The same SO(2) minor survives in the full 23-parameter model. -/
theorem so2_certificate : MinorWitness (jacobianAt soRows (fun i => (witness i : ℝ)))
    (genericJacobian soRows) so2SlicePickRow (sliceCol ∘ so2SlicePickCol) :=
  certify_polynomial_minor (formalJacobian soRows) witness so2SlicePickRow
    (sliceCol ∘ so2SlicePickCol) so2SliceA so2SliceInv (full_selection_source _ _ _) so2SliceModularInverse

end Tier1B.Band

namespace Tier1B.Band
open Matrix MvPolynomial

/-- Enumerating a coordinate set in another order preserves its row space. -/
private theorem rank_from_list {F : Type*} [Field F] {m n : ℕ} (l : List Row)
    (r : Fin m → Row) (h : l.Perm (List.ofFn r)) (g : Row → Fin n → F) :
    Matrix.rank (fun (i : Fin l.length) (j : Fin n) => g (l.get i) j) =
      Matrix.rank (fun (i : Fin m) (j : Fin n) => g (r i) j) := by
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  have he : Set.range (g ∘ l.get) = Set.range (g ∘ r) := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_ofFn.mp (h.mem_iff.mp (l.get_mem i))
      exact ⟨j,congrArg g hj⟩
    · rintro ⟨i,rfl⟩
      obtain ⟨j,hj⟩ := List.mem_iff_get.mp (h.mem_iff.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩))
      exact ⟨j,congrArg g hj⟩
  change Module.finrank F (Submodule.span F (Set.range (g ∘ l.get))) =
    Module.finrank F (Submodule.span F (Set.range (g ∘ r)))
  rw [he]

private theorem generic_rank_list {m : ℕ} (l : List Row) (r : Fin m → Row)
    (h : l.Perm (List.ofFn r)) :
    (genericJacobian l.get).rank = (genericJacobian r).rank :=
  rank_from_list l r h (fun a j => algebraMap ParameterPoly (FractionRing ParameterPoly) (pderiv j (polys a)))

private theorem slice_rank_list {m : ℕ} (l : List Row) (r : Fin m → Row)
    (h : l.Perm (List.ofFn r)) :
    (sliceGenericJacobian l.get).rank = (sliceGenericJacobian r).rank :=
  rank_from_list l r h (fun a j => algebraMap SlicePoly (FractionRing SlicePoly) (pderiv j (slicePolys a)))

end Tier1B.Band

namespace Tier1B.Band

theorem o2_generic_rank : (genericJacobian oRows).rank = 19 :=
  le_antisymm generic_o_rank_le o2_certificate.generic_rank

theorem so2_generic_rank : (genericJacobian soRows).rank = 20 :=
  le_antisymm so2_full_rank_le so2_certificate.generic_rank

theorem so2_slice_full_rank : (sliceGenericJacobian soRows).rank = 20 :=
  le_antisymm (Matrix.rank_le_width _) so2Slice_certificate.generic_rank

theorem boundary_full_rank : (genericJacobian boundaryRows).rank = 20 :=
  le_antisymm generic_boundary_rank_le d12_certificate.generic_rank

theorem boundary_slice_full_rank : (sliceGenericJacobian boundaryRows).rank = 20 :=
  le_antisymm (Matrix.rank_le_width _) d12Slice_certificate.generic_rank

/-- The Jacobians use the order obtained by enumerating the surviving frequency words
at the specified sampling length. -/
theorem bandlimited_ranks {L : ℕ} (h : 13 ≤ L) :
    (genericJacobian (coordinates true L).get).rank = 19 ∧
    (genericJacobian (coordinates false L).get).rank = 20 ∧
    (sliceGenericJacobian (coordinates false L).get).rank = 20 := by
  obtain ⟨hD,hC⟩ := discrete_coordinate_tables h
  exact ⟨(generic_rank_list _ _ (List.Perm.of_eq hD)).trans o2_generic_rank,
    (generic_rank_list _ _ (List.Perm.of_eq hC)).trans so2_generic_rank,
    (slice_rank_list _ _ (List.Perm.of_eq hC)).trans so2_slice_full_rank⟩

theorem boundary_jump :
    (genericJacobian (coordinates true 12).get).rank = 20 ∧
    (sliceGenericJacobian (coordinates true 12).get).rank = 20 ∧
    (genericJacobian (coordinates true 13).get).rank = 19 :=
  ⟨(generic_rank_list _ _ boundary_coordinate_table).trans boundary_full_rank,
   (slice_rank_list _ _ boundary_coordinate_table).trans boundary_slice_full_rank,
   (bandlimited_ranks (L := 13) le_rfl).1⟩

theorem boundary_real_witness_ranks :
    (jacobianAt boundaryRows (fun i => (witness i : ℝ))).rank = 20 ∧
    (sliceJacobianAt boundaryRows (fun i => (sliceWitness i : ℝ))).rank = 20 :=
  ⟨le_antisymm (boundary_rank_everywhere _) d12_certificate.real_rank,
    le_antisymm (Matrix.rank_le_width _) d12Slice_certificate.real_rank⟩

end Tier1B.Band
