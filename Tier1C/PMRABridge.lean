import Mathlib

/-! # Odd projected MRA in time coordinates

The input and output tensors retain their ordered slots. The fold sums one
positive and one negative site independently in each slot. -/

namespace Tier1C

open scoped BigOperators

abbrev Site (q : ℕ) := ZMod (2*q+1)
abbrev Signal (q : ℕ) := Site q → ℝ
abbrev Tensor (q d : ℕ) := (Fin d → Site q) → ℝ
abbrev FoldedTensor (q d : ℕ) := (Fin d → Fin q) → ℝ

variable {q d : ℕ}

def shift (s : Site q) (x : Signal q) : Signal q := fun i => x (i - s)
def reflect (x : Signal q) : Signal q := fun i => x (-i)

def signedSite (j : Fin q) (b : Bool) : Site q :=
  if b then -((j.val + 1 : ℕ) : Site q) else ((j.val + 1 : ℕ) : Site q)

noncomputable def fold (x : Signal q) (j : Fin q) : ℝ :=
  x (signedSite j false) + x (signedSite j true)

theorem fold_reflect (x : Signal q) : fold (reflect x) = fold x := by
  funext j
  simp [fold, reflect, signedSite, add_comm]

noncomputable def powerTensor {α : Type*} (x : α → ℝ) (d : ℕ) : (Fin d → α) → ℝ :=
  fun I => ∏ j, x (I j)

/-- Average over all L rotations and their L reflected images. -/
noncomputable def fullMoment (x : Signal q) (d : ℕ) : Tensor q d :=
  ((2 * (2*q+1) : ℝ)⁻¹) • ∑ s : Site q,
    (powerTensor (shift s x) d + powerTensor (reflect (shift s x)) d)

/-- Rotate first, then observe the d-fold outer power of the folded signal. -/
noncomputable def projectedMoment (x : Signal q) (d : ℕ) : FoldedTensor q d :=
  ((2*q+1 : ℝ)⁻¹) • ∑ s : Site q, powerTensor (fold (shift s x)) d

/-- Tensor power of the time-domain fold, before restriction to invariant tensors. -/
noncomputable def push (q d : ℕ) : Tensor q d →ₗ[ℝ] FoldedTensor q d where
  toFun T I := ∑ b : Fin d → Bool, T (fun j => signedSite (I j) (b j))
  map_add' T U := by
    funext I
    simp [Finset.sum_add_distrib]
  map_smul' r T := by
    funext I
    simp [Finset.mul_sum]

theorem push_powerTensor (x : Signal q) :
    push q d (powerTensor x d) = powerTensor (fold x) d := by
  funext I
  change (∑ b : Fin d → Bool, ∏ j, x (signedSite (I j) (b j))) = _
  rw [← Fintype.prod_sum (fun (j : Fin d) (b : Bool) => x (signedSite (I j) b))]
  simp [powerTensor, fold, add_comm]

theorem push_fullMoment (x : Signal q) (d : ℕ) :
    push q d (fullMoment x d) = projectedMoment x d := by
  classical
  unfold fullMoment projectedMoment
  simp only [map_smul, map_sum, map_add, push_powerTensor, fold_reflect]
  funext I
  simp only [Pi.smul_apply, Finset.sum_apply, Pi.add_apply, smul_eq_mul,
    Finset.sum_add_distrib]
  field_simp
  ring

noncomputable def fullMixture {K : ℕ} (X : Fin K → Signal q) (w : Fin K → ℝ) (d : ℕ) :
    Tensor q d := ∑ k, w k • fullMoment (X k) d

noncomputable def projectedMixture {K : ℕ} (X : Fin K → Signal q) (w : Fin K → ℝ) (d : ℕ) :
    FoldedTensor q d := ∑ k, w k • projectedMoment (X k) d

theorem push_fullMixture {K : ℕ} (X : Fin K → Signal q) (w : Fin K → ℝ) (d : ℕ) :
    push q d (fullMixture X w d) = projectedMixture X w d := by
  classical
  simp [fullMixture, projectedMixture, push_fullMoment]

/-- The rotations and reflections acting on the actual signal. -/
def dihedralView {q : ℕ} : DihedralGroup (2*q+1) → Signal q → Signal q
  | .r s, x => shift s x
  | .sr s, x => reflect (shift s x)

theorem dihedralView_mul {q : ℕ} (g h : DihedralGroup (2*q+1)) (x : Signal q) :
    dihedralView (g*h) x = dihedralView g (dihedralView h x) := by
  funext j
  cases g <;> cases h <;> simp [dihedralView, shift, reflect] <;> congr 1 <;> abel_nf

/-- The split rotation/reflection expression is the uniform group moment. -/
theorem fullMoment_group_average {q : ℕ} (x : Signal q) (d : ℕ) :
    fullMoment x d = (Fintype.card (DihedralGroup (2*q+1)) : ℝ)⁻¹ •
      ∑ g : DihedralGroup (2*q+1), powerTensor (dihedralView g x) d := by
  let e : Site q ⊕ Site q ≃ DihedralGroup (2*q+1) :=
    { toFun := Sum.elim DihedralGroup.r DihedralGroup.sr
      invFun := fun | .r s => .inl s | .sr s => .inr s
      left_inv := by rintro (s|s) <;> rfl
      right_inv := by rintro (s|s) <;> rfl }
  rw [DihedralGroup.card]
  push_cast
  unfold fullMoment
  congr 1
  rw [← e.sum_comp, Fintype.sum_sum_type, Finset.sum_add_distrib]
  rfl

def invariantSpace (q d : ℕ) : Submodule ℝ (Tensor q d) where
  carrier := {T | (∀ (I : Fin d → Site q) (σ : Equiv.Perm (Fin d)), T (I ∘ σ) = T I) ∧
    (∀ (I : Fin d → Site q) (s : Site q), T (fun j => I j + s) = T I) ∧
    (∀ I : Fin d → Site q, T (fun j => - I j) = T I)}
  zero_mem' := ⟨by intros; rfl, by intros; rfl, by intros; rfl⟩
  add_mem' := by
    intro a b ⟨ap, at', an⟩ ⟨bp, bt, bn⟩
    exact ⟨fun I σ => congrArg₂ (· + ·) (ap I σ) (bp I σ),
      fun I s => congrArg₂ (· + ·) (at' I s) (bt I s),
      fun I => congrArg₂ (· + ·) (an I) (bn I)⟩
  smul_mem' := by
    intro r a ⟨p,t,n⟩
    exact ⟨fun I σ => congrArg (r * ·) (p I σ), fun I s => congrArg (r * ·) (t I s),
      fun I => congrArg (r * ·) (n I)⟩

theorem fullMoment_mem {q : ℕ} (x : Signal q) (d : ℕ) :
    fullMoment x d ∈ invariantSpace q d := by
  apply (invariantSpace q d).smul_mem
  constructor
  · intro I σ
    simp only [Finset.sum_apply, Pi.add_apply, powerTensor, Function.comp_apply]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg₂ (· + ·) (Equiv.prod_comp σ (fun j => shift s x (I j)))
      (Equiv.prod_comp σ (fun j => reflect (shift s x) (I j)))
  constructor
  · intro I t
    simp only [Finset.sum_apply, Pi.add_apply, powerTensor, shift, reflect, Finset.sum_add_distrib]
    congr 1
    · convert Equiv.sum_comp (Equiv.subRight t) (fun s : Site q => ∏ j, x (I j - s)) using 2 with s
      congr 1
      ext j
      simp [Equiv.subRight]
      abel_nf
    · convert Equiv.sum_comp (Equiv.addRight t) (fun s : Site q => ∏ j, x (-I j - s)) using 2 with s
      congr 1
      ext j
      simp [Equiv.addRight]
      abel_nf
  · intro I
    simp only [Finset.sum_apply, Pi.add_apply, powerTensor, shift, reflect, neg_neg, add_comm]

theorem mixture_mem_invariantSpace {q d K : ℕ} (X : Fin K → Signal q) (w : Fin K → ℝ) :
    ∑ i, w i • fullMoment (X i) d ∈ invariantSpace q d :=
  Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (fullMoment_mem (X i) d))

/-- The operator on the entire symmetric dihedral-invariant tensor space. -/
noncomputable def invariantPush (q d : ℕ) :
    invariantSpace q d →ₗ[ℝ] FoldedTensor q d := (push q d).comp (invariantSpace q d).subtype

theorem mixture_fibers_of_injective (h : Function.Injective (invariantPush q d))
    {K K' : ℕ} (X : Fin K → Signal q) (w : Fin K → ℝ)
    (Y : Fin K' → Signal q) (v : Fin K' → ℝ) :
    projectedMixture X w d = projectedMixture Y v d ↔ fullMixture X w d = fullMixture Y v d := by
  rw [← push_fullMixture, ← push_fullMixture]
  constructor
  · intro he
    exact congrArg Subtype.val (h (a₁ := ⟨_, mixture_mem_invariantSpace X w⟩)
      (a₂ := ⟨_, mixture_mem_invariantSpace Y v⟩) he)
  · exact congrArg (push q d)


noncomputable section

/-- One of the two nonzero sites in a reflection pair. -/
def positiveSite {q : ℕ} (j : Fin q) : ZMod (2 * q + 1) :=
  (j.val + 1 : ℕ)

theorem positiveSite_val {q : ℕ} (j : Fin q) :
    (positiveSite j).val = j.val + 1 :=
  ZMod.val_natCast_of_lt (by omega)

theorem positiveSite_ne_zero {q : ℕ} (j : Fin q) : positiveSite j ≠ 0 := by
  intro h
  have hh := (ZMod.val_eq_zero _).mpr h
  rw [positiveSite_val] at hh
  omega

theorem neg_positiveSite_val {q : ℕ} (j : Fin q) :
    (-positiveSite j).val = 2*q + 1 - (j.val + 1) := by
  letI : NeZero (positiveSite j) := ⟨positiveSite_ne_zero j⟩
  rw [ZMod.val_neg_of_ne_zero, positiveSite_val]

private def indexedSite {q : ℕ} : Option (Fin q ⊕ Fin q) → ZMod (2 * q + 1)
  | none => 0
  | some (.inl j) => positiveSite j
  | some (.inr j) => -positiveSite j

private def splitSite {q : ℕ} (z : ZMod (2*q+1)) : Option (Fin q ⊕ Fin q) :=
  if h0 : z.val = 0 then none
  else if hp : z.val ≤ q then some (.inl ⟨z.val-1, by omega⟩)
  else some (.inr ⟨2*q-z.val, by have := z.val_lt; omega⟩)

private theorem split_indexedSite {q : ℕ} (i : Option (Fin q ⊕ Fin q)) :
    splitSite (indexedSite i) = i := by
  rcases i with _ | (j | j)
  · simp [indexedSite, splitSite]
  · simp [indexedSite, splitSite, positiveSite_val, show j.val + 1 ≤ q by omega]
  · simp only [indexedSite, splitSite, neg_positiveSite_val]
    rw [dif_neg (by omega), dif_neg (by omega)]
    congr 3
    omega

private theorem signed_splitSite {q : ℕ} (z : ZMod (2*q+1)) :
    indexedSite (splitSite z) = z := by
  apply ZMod.val_injective
  unfold splitSite
  split_ifs with hz hp
  · simpa [indexedSite] using hz.symm
  · simp only [indexedSite, positiveSite_val]
    omega
  · simp only [indexedSite, neg_positiveSite_val]
    have := z.val_lt
    omega

/-- Partition an odd cycle into its origin and the two halves paired by reflection. -/
def indexedSiteEquiv (q : ℕ) : Option (Fin q ⊕ Fin q) ≃ ZMod (2*q+1) :=
  ⟨indexedSite, splitSite, split_indexedSite, signed_splitSite⟩

theorem sum_indexedSites {q : ℕ} {A : Type*} [AddCommMonoid A] (f : ZMod (2*q+1) → A) :
    ∑ z, f z = f 0 + (∑ j : Fin q, f (positiveSite j)) +
        ∑ j : Fin q, f (-positiveSite j) := by
  rw [← (indexedSiteEquiv q).sum_comp f, Fintype.sum_option, Fintype.sum_sum_type]
  simp [indexedSiteEquiv, indexedSite, add_assoc]

/-- The time-domain transpose: pad by a zero at the omitted site, extend evenly. -/
def foldDual {q : ℕ} {A : Type*} [Zero A] (y : Fin q → A) (z : ZMod (2*q+1)) : A :=
  match (indexedSiteEquiv q).symm z with
  | none => 0
  | some (.inl j) => y j
  | some (.inr j) => y j

@[simp] theorem foldDual_zero {q : ℕ} {A : Type*} [Zero A] (y : Fin q → A) :
    foldDual y 0 = 0 := by
  change foldDual y ((indexedSiteEquiv q) none) = 0
  simp [foldDual]

@[simp] theorem foldDual_positiveSite {q : ℕ} {A : Type*} [Zero A] (y : Fin q → A) (j : Fin q) :
    foldDual y (positiveSite j) = y j := by
  change foldDual y ((indexedSiteEquiv q) (some (.inl j))) = y j
  simp [foldDual]

@[simp] theorem foldDual_neg_positiveSite {q : ℕ} {A : Type*} [Zero A] (y : Fin q → A)
    (j : Fin q) : foldDual y (-positiveSite j) = y j := by
  change foldDual y ((indexedSiteEquiv q) (some (.inr j))) = y j
  simp [foldDual]

theorem foldDual_even {q : ℕ} {A : Type*} [Zero A] (y : Fin q → A) :
    (foldDual y).Even := by
  intro z
  obtain ⟨i, rfl⟩ := (indexedSiteEquiv q).surjective z
  rcases i with _ | (j | j)
  · change foldDual y (-0) = foldDual y 0
    simp
  · change foldDual y (-positiveSite j) = foldDual y (positiveSite j)
    simp
  · change foldDual y (- -positiveSite j) = foldDual y (-positiveSite j)
    simp

theorem mem_range_foldDual_iff {q : ℕ} {A : Type*} [Zero A] (t : ZMod (2*q+1) → A) :
    (∃ y, foldDual y = t) ↔ t.Even ∧ t 0 = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨foldDual_even y, foldDual_zero y⟩
  · rintro ⟨he, hz⟩
    refine ⟨fun j => t (positiveSite j), funext fun z => ?_⟩
    obtain ⟨i, rfl⟩ := (indexedSiteEquiv q).surjective z
    rcases i with _ | (j | j)
    · exact (foldDual_zero _).trans hz.symm
    · exact foldDual_positiveSite _ j
    · exact (foldDual_neg_positiveSite _ j).trans (he _).symm

theorem positiveSite_inj {q : ℕ} {i j : Fin q} :
    positiveSite i = positiveSite j ↔ i = j := by
  constructor
  · intro h
    have hh := congrArg ZMod.val h
    simp only [positiveSite_val, Nat.add_left_inj] at hh
    exact Fin.ext hh
  · rintro rfl
    rfl

theorem neg_positiveSite_ne_positiveSite {q : ℕ} (i j : Fin q) :
    -positiveSite i ≠ positiveSite j := by
  intro h
  have hh := congrArg ZMod.val h
  rw [neg_positiveSite_val, positiveSite_val] at hh
  omega

/-- Entrywise formula, with one contribution per signed lift of an output site. -/
theorem foldDual_eq_sum {q : ℕ} {A : Type*} [AddCommMonoid A] (y : Fin q → A)
    (z : ZMod (2*q+1)) :
    foldDual y z = ∑ j, ∑ b : Bool,
      if (if b then -positiveSite j else positiveSite j) = z then y j else 0 := by
  obtain ⟨i, rfl⟩ := (indexedSiteEquiv q).surjective z
  rcases i with _ | (j | j)
  · change foldDual y 0 = _
    simp [indexedSiteEquiv, indexedSite, positiveSite_ne_zero]
  · change foldDual y (positiveSite j) = _
    change foldDual y (positiveSite j) = ∑ k, ∑ b : Bool,
      if (if b then -positiveSite k else positiveSite k) = positiveSite j then y k else 0
    simp [neg_positiveSite_ne_positiveSite, positiveSite_inj]
  · change foldDual y (-positiveSite j) = ∑ k, ∑ b : Bool,
      if (if b then -positiveSite k else positiveSite k) = -positiveSite j then y k else 0
    have hn (i : Fin q) : positiveSite i ≠ -positiveSite j :=
      Ne.symm (neg_positiveSite_ne_positiveSite _ _)
    simp [hn, positiveSite_inj]

/-- Adjoint identity for the two-site fold in the time basis. -/
theorem foldDual_pairing {q : ℕ} {A : Type*} [CommSemiring A]
    (x : ZMod (2*q+1) → A) (y : Fin q → A) :
    ∑ z, x z * foldDual y z = ∑ j, (x (positiveSite j) + x (-positiveSite j)) * y j := by
  rw [sum_indexedSites]
  simp only [foldDual_zero, mul_zero, foldDual_positiveSite, zero_add, foldDual_neg_positiveSite,
    add_mul, Finset.sum_add_distrib]

/-- With the unnormalized DFT the missing time coordinate cuts out this exact hyperplane. -/
theorem dft_foldDual_range_iff {q : ℕ} (u : ZMod (2*q+1) → ℂ) :
    (∃ y : Fin q → ℂ, ZMod.dft (foldDual y) = u) ↔
      u.Even ∧ u 0 = -2 * ∑ j : Fin q, u (positiveSite j) := by
  have hc : ((2 * q + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have center (hu : u.Even) : (ZMod.dft.symm u) 0 = 0 ↔
      u 0 = -2 * ∑ j : Fin q, u (positiveSite j) := by
    rw [ZMod.invDFT_apply', neg_zero, ZMod.dft_apply_zero, sum_indexedSites]
    have hn (j : Fin q) : u (-positiveSite j) = u (positiveSite j) := hu _
    simp only [smul_eq_mul, mul_eq_zero, inv_eq_zero, hc, false_or, hn]
    constructor <;> intro h <;> linear_combination h
  constructor
  · rintro ⟨y, rfl⟩
    have he := ZMod.dft_even_iff.mpr (foldDual_even y)
    refine ⟨he, (center he).mp ?_⟩
    simp
  · rintro ⟨hu, h0⟩
    have ht : (ZMod.dft.symm u).Even := ZMod.dft_even_iff.mp (by simpa using hu)
    obtain ⟨y, hy⟩ := (mem_range_foldDual_iff _).mpr ⟨ht, (center hu).mpr h0⟩
    exact ⟨y, by rw [hy, LinearEquiv.apply_symm_apply]⟩

/-- Contraction with an independently chosen complex covector in each slot. -/
def mixedContraction {q d : ℕ} (T : Tensor q d) (v : Fin d → Site q → ℂ) : ℂ :=
  ∑ I : Fin d → Site q, (T I : ℂ) * ∏ j, v j (I j)

/-- Positive-sign, unnormalized Fourier coefficient of the time-domain tensor. -/
def spectralCoeff {q d : ℕ} (T : Tensor q d) (k : Fin d → Site q) : ℂ :=
  mixedContraction T (fun j i => ZMod.stdAddChar (k j * i))

/-- Independent Fourier synthesis in each slot of an ordered contraction. -/
theorem mixedContraction_synthesis {q d : ℕ} (T : Tensor q d) (u : Fin d → Site q → ℂ) :
    mixedContraction T (fun j i => ∑ k, u j k * ZMod.stdAddChar (k * i)) =
    ∑ k : Fin d → Site q, spectralCoeff T k * ∏ j, u j (k j) := by
  classical
  unfold spectralCoeff mixedContraction
  simp only [Fintype.prod_sum, Finset.mul_sum, Finset.sum_mul, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro I _
  ring

/-- Fourier characters span every time test in every slot. -/
theorem eq_zero_of_spectralCoeff_zero {q d : ℕ} {T : Tensor q d}
    (h : ∀ k, spectralCoeff T k = 0) : T = 0 := by
  classical
  funext I
  let δ (j : Fin d) (i : Site q) : ℂ := if i = I j then 1 else 0
  let u (j : Fin d) (k : Site q) : ℂ := ((2*q+1 : ℕ) : ℂ)⁻¹ * ZMod.dft (δ j) k
  have hs (j : Fin d) (i : Site q) : ∑ k, u j k * ZMod.stdAddChar (k * i) = δ j i := by
    have hi := congrFun (ZMod.dft.symm_apply_apply (δ j)) i
    rw [ZMod.invDFT_apply] at hi
    simpa [u, smul_eq_mul, mul_comm (ZMod.stdAddChar _), Finset.mul_sum, mul_assoc] using hi
  have hc := mixedContraction_synthesis T u
  simp only [hs, h, zero_mul, Finset.sum_const_zero, mixedContraction] at hc
  have hδ (J : Fin d → Site q) : ∏ j, δ j (J j) = if J = I then 1 else 0 := by
    by_cases hJ : J = I
    · simp [hJ, δ]
    · have hn : ∃ j, J j ≠ I j := Function.ne_iff.mp hJ
      obtain ⟨j, hj⟩ := hn
      rw [if_neg hJ]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [δ, hj])
  simp only [hδ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at hc
  exact_mod_cast hc

theorem spectralCoeff_neg {q d : ℕ} {T : Tensor q d}
    (h : ∀ I, T (fun j => -I j) = T I) (k : Fin d → Site q) :
    spectralCoeff T (fun j => -k j) = spectralCoeff T k := by
  classical
  unfold spectralCoeff mixedContraction
  refine Fintype.sum_equiv (Equiv.neg (Fin d → Site q)) _ _ (fun I => ?_)
  simp only [Equiv.neg_apply, Pi.neg_apply, mul_neg, neg_mul]
  rw [← h I]
  rfl

theorem spectralCoeff_perm {q d : ℕ} {T : Tensor q d}
    (h : ∀ (σ : Equiv.Perm (Fin d)) I, T (I ∘ σ) = T I)
    (σ : Equiv.Perm (Fin d)) (k : Fin d → Site q) :
    spectralCoeff T (k ∘ σ) = spectralCoeff T k := by
  classical
  unfold spectralCoeff mixedContraction
  let e : Equiv.Perm (Fin d → Site q) := Equiv.arrowCongr σ (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun I => ?_)
  change (T I : ℂ) * _ = (T (I ∘ σ.symm) : ℂ) * _
  rw [h]
  congr 1
  refine Fintype.prod_equiv σ _ _ (fun j => ?_)
  simp [e, Function.comp_def]

theorem spectralCoeff_zero_of_sum_ne {q d : ℕ} {T : Tensor q d}
    (ht : ∀ (s : Site q) I, T (fun j => I j + s) = T I)
    {k : Fin d → Site q} (hk : ∑ j, k j ≠ 0) : spectralCoeff T k = 0 := by
  classical
  let c : ℂ := ZMod.stdAddChar (∑ j, k j)
  have hc : c ≠ 1 := by
    exact fun h => hk (ZMod.injective_stdAddChar (by simpa [c] using h :
      ZMod.stdAddChar (∑ j, k j) = ZMod.stdAddChar (0 : Site q)))
  have hp : ∏ j, ZMod.stdAddChar (k j) = c := by
    symm
    change ZMod.stdAddChar (∑ j, k j) = _
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, AddChar.map_add_eq_mul, ih]
  have hfix : spectralCoeff T k = spectralCoeff T k * c := by
    unfold spectralCoeff mixedContraction
    rw [Finset.sum_mul]
    let e : Equiv.Perm (Fin d → Site q) := Equiv.addRight (fun _ => -1)
    refine Fintype.sum_equiv e _ _ (fun I => ?_)
    let J : Fin d → Site q := e I
    have hJ (j : Fin d) : I j = J j + 1 := by simp [J,e]
    change (T I : ℂ) * _ = (T J : ℂ) * _ * c
    have hI : I = fun j => J j + 1 := funext hJ
    calc
      _ = (T (fun j => J j + 1) : ℂ) * ∏ j, ZMod.stdAddChar (k j * (J j + 1)) := by
        rw [← hI]
        congr 1
        exact Finset.prod_congr rfl fun j _ => congrArg (fun a => ZMod.stdAddChar (k j * a)) (hJ j)
      _ = _ := by
        rw [ht]
        simp only [mul_add, mul_one, AddChar.map_add_eq_mul, Finset.prod_mul_distrib, hp, mul_assoc]
        rfl
  exact (mul_eq_zero.mp (show spectralCoeff T k * (1 - c) = 0 by
    rw [mul_sub, mul_one, ← hfix, sub_self])).resolve_right (sub_ne_zero.mpr hc.symm)

private theorem sum_pullback {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] (s : β → γ → α) (T : (Fin d → α) → ℂ) (y : Fin d → β → ℂ) :
    (∑ I, T I * ∏ j, (∑ a, ∑ b, if s a b = I j then y j a else 0)) =
    ∑ J : Fin d → β, (∑ b : Fin d → γ, T (fun j => s (J j) (b j))) * ∏ j, y j (J j) := by
  classical
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro J _
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Fintype.prod_ite_zero, ← funext_iff, mul_ite, mul_zero]
  simp

private theorem tests_detect {β : Type*} [Fintype β] (P : (Fin d → β) → ℂ) :
    (∀ y : Fin d → β → ℂ, (∑ J, P J * ∏ j, y j (J j)) = 0) ↔ P = 0 := by
  classical
  constructor
  · intro h
    funext J
    have hh := h (fun j x => if J j = x then 1 else 0)
    simp_rw [Fintype.prod_ite_zero, ← funext_iff] at hh
    simpa [mul_ite] using hh
  · rintro rfl y
    simp

theorem mixedContraction_foldDual (T : Tensor q d) (y : Fin d → Fin q → ℂ) :
    mixedContraction T (fun j => foldDual (y j)) =
      ∑ J, ((push q d T J : ℝ) : ℂ) * ∏ j, y j (J j) := by
  classical
  unfold mixedContraction
  simp_rw [foldDual_eq_sum]
  convert sum_pullback signedSite (fun I => (T I : ℂ)) y using 1
  simp [push]

theorem push_zero_iff_foldDual (T : Tensor q d) : push q d T = 0 ↔
    ∀ y : Fin d → Fin q → ℂ, mixedContraction T (fun j => foldDual (y j)) = 0 := by
  simp_rw [mixedContraction_foldDual]
  rw [tests_detect]
  constructor
  · intro h
    funext J
    simp [h]
  · intro h
    funext J
    have hh : ((push q d T J : ℝ) : ℂ) = 0 := congrFun h J
    exact_mod_cast hh

/-- Independent test vectors in every slot: restriction to the folded domain is
exactly restriction in even Fourier coordinates to one DC hyperplane per slot. -/
theorem foldDual_tests_iff_fourier {q d : ℕ} (P : (Fin d → ZMod (2*q+1) → ℂ) → ℂ) :
    (∀ y : Fin d → Fin q → ℂ, P (fun j => foldDual (y j)) = 0) ↔
      ∀ u : Fin d → ZMod (2*q+1) → ℂ,
        (∀ j, (u j).Even ∧ u j 0 = -2 * ∑ k : Fin q, u j (positiveSite k)) →
          P (fun j => ZMod.dft.symm (u j)) = 0 := by
  constructor
  · intro h u hu
    choose y hy using fun j => (dft_foldDual_range_iff (u j)).2 (hu j)
    simpa only [← hy, LinearEquiv.symm_apply_apply] using h y
  · intro h y
    simpa only [LinearEquiv.symm_apply_apply] using h (fun j => ZMod.dft (foldDual (y j)))
      (fun j => (dft_foldDual_range_iff _).1 ⟨y j, rfl⟩)

/-- The reflection average of a pair of Fourier characters. -/
def cosineWave {q : ℕ} (k t : ZMod (2*q+1)) : ℂ :=
  (ZMod.stdAddChar (k*t) + ZMod.stdAddChar ((-k)*t)) / 2

theorem cosineWave_even {q : ℕ} (k : ZMod (2*q+1)) : (cosineWave k).Even := by
  intro t
  simp only [cosineWave, mul_neg, neg_mul, neg_neg, add_comm]

@[simp] theorem cosineWave_at_zero {q : ℕ} (k : ZMod (2*q+1)) : cosineWave k 0 = 1 := by
  simp [cosineWave]

@[simp] theorem cosineWave_zero_frequency {q : ℕ} (t : ZMod (2*q+1)) : cosineWave 0 t = 1 := by
  simp [cosineWave]

/-- Subtract the DC wave to obtain a genuine folded test. -/
theorem cosineWave_sub_dc_mem_foldDual {q : ℕ} (k : ZMod (2*q+1)) :
    ∃ y : Fin q → ℂ, foldDual y = fun t => cosineWave k t - cosineWave 0 t := by
  apply (mem_range_foldDual_iff _).2
  exact ⟨fun t => congrArg₂ (· - ·) (cosineWave_even k t) (cosineWave_even 0 t), by simp⟩

/-- Flipping at most two positions in a zero-sum frequency tuple only permutes it. -/
private theorem flip_small {q d : ℕ} (k l : Fin d → Site q) (E : Finset (Fin d))
    (he : E.card ≤ 2) (hs : ∀ i ∈ E, l i = - k i) (hn : ∀ i ∉ E, l i = k i)
    (hk : ∑ j, k j = 0) (hl : ∑ j, l j = 0) :
    ∃ σ : Equiv.Perm (Fin d), l = k ∘ σ := by
  classical
  have h₁ := Finset.sum_add_sum_compl E k
  have h₂ := Finset.sum_add_sum_compl E l
  have h₃ : ∑ j ∈ Eᶜ, l j = ∑ j ∈ Eᶜ, k j :=
    Finset.sum_congr rfl fun j hj => hn j (Finset.mem_compl.mp hj)
  have h₄ : ∑ j ∈ E, l j = -(∑ j ∈ E, k j) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hs
  rw [h₃, h₄, hl] at h₂
  rw [hk] at h₁
  have hneg : -(∑ j ∈ E, k j) = ∑ j ∈ E, k j := add_right_cancel (h₂.trans h₁.symm)
  have hzero : ∑ j ∈ E, k j = 0 := by
    rcases (ZMod.neg_eq_self_iff _).mp hneg with h | h
    · exact h
    · omega
  interval_cases hold : E.card
  · have hE := Finset.card_eq_zero.mp hold
    exact ⟨1, funext fun j => hn j (by simp [hE])⟩
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hold
    simp only [Finset.sum_singleton] at hzero
    refine ⟨1, funext fun i => ?_⟩
    by_cases hi : i = a
    · subst i
      simpa [hzero] using hs a (by simp)
    · exact hn i (by simpa using hi)
  · obtain ⟨a,b,hab,rfl⟩ := Finset.card_eq_two.mp hold
    simp [hab] at hzero
    refine ⟨Equiv.swap a b, funext fun i => ?_⟩
    by_cases ha : i = a
    · subst i
      rw [Function.comp_apply, Equiv.swap_apply_left, hs a (by simp)]
      exact neg_eq_of_add_eq_zero_right hzero
    by_cases hb : i = b
    · subst i
      rw [Function.comp_apply, Equiv.swap_apply_right, hs b (by simp)]
      exact neg_eq_of_add_eq_zero_left hzero
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne ha hb]
    exact hn i (by simp [ha, hb])

/-- For degree at most four, an absolute frequency tuple supports at most one
zero-sum frequency orbit under reflection and permutation of tensor slots. -/
theorem signed_freq_unique {q d : ℕ} (hd : d ≤ 4) {k l : Fin d → Site q}
    (hk : ∑ j, k j = 0) (hl : ∑ j, l j = 0)
    (hs : ∀ j, l j = k j ∨ l j = -k j) :
    ∃ σ : Equiv.Perm (Fin d), l = k ∘ σ ∨ l = fun j => -(k (σ j)) := by
  classical
  let E := Finset.univ.filter (fun i => l i ≠ k i)
  have he (i : Fin d) : i ∈ E ↔ l i ≠ k i := by simp [E]
  have hp i (hi : i ∈ E) : l i = -k i := (hs i).resolve_left ((he i).mp hi)
  have hn i (hi : i ∉ E) : l i = k i := by simpa [he] using hi
  by_cases h : E.card ≤ 2
  · obtain ⟨σ,hσ⟩ := flip_small k l E h hp hn hk hl
    exact ⟨σ, Or.inl hσ⟩
  · have hc : Eᶜ.card ≤ 2 := by rw [Finset.card_compl, Fintype.card_fin]; omega
    obtain ⟨σ,hσ⟩ := flip_small (fun i => -k i) l Eᶜ hc
      (fun i hi => by simpa using hn i (Finset.mem_compl.mp hi))
      (fun i hi => hp i (by simpa using hi)) (by simp [hk]) hl
    exact ⟨σ, Or.inr hσ⟩

theorem push_zero_iff_cosine_hyperplane (T : Tensor q d) : push q d T = 0 ↔
    ∀ u : Fin d → Site q → ℂ,
      (∀ j, (u j).Even ∧ u j 0 = -2 * ∑ k : Fin q, u j (positiveSite k)) →
        mixedContraction T (fun j => ZMod.dft.symm (u j)) = 0 :=
  (push_zero_iff_foldDual T).trans (foldDual_tests_iff_fourier _)

/-- The signed frequency in each independently reflected slot. -/
def signedFreq {q d : ℕ} (k : Fin d → Site q) (s : Fin d → Bool) : Fin d → Site q :=
  fun j => if s j then -(k j) else k j

@[simp] theorem wave_neg {q : ℕ} (k i : Site q) : cosineWave (-k) i = cosineWave k i := by
  simp only [cosineWave, neg_neg, add_comm]

/-- The coefficient tensor tested by independently chosen cosine covectors. -/
def evenCoeff {q d : ℕ} (T : Tensor q d) (k : Fin d → Site q) : ℂ :=
  mixedContraction T (fun j => cosineWave (k j))

theorem evenCoeff_signedFreq {q d : ℕ} (T : Tensor q d) (k : Fin d → Site q)
    (s : Fin d → Bool) : evenCoeff T (signedFreq k s) = evenCoeff T k := by
  change mixedContraction T _ = mixedContraction T _
  congr 1
  funext j i
  cases h : s j <;> simp [signedFreq, h]

theorem evenCoeff_perm {q d : ℕ} {T : Tensor q d}
    (h : ∀ (σ : Equiv.Perm (Fin d)) I, T (I ∘ σ) = T I)
    (σ : Equiv.Perm (Fin d)) (k : Fin d → Site q) :
    evenCoeff T (k ∘ σ) = evenCoeff T k := by
  classical
  unfold evenCoeff mixedContraction
  let e : Equiv.Perm (Fin d → Site q) := Equiv.arrowCongr σ (Equiv.refl _)
  refine Fintype.sum_equiv e _ _ (fun I => ?_)
  change (T I : ℂ) * _ = (T (I ∘ σ.symm) : ℂ) * _
  rw [h]
  congr 1
  refine Fintype.prod_equiv σ _ _ (fun j => ?_)
  simp [e, Function.comp_def]

theorem evenCoeff_eq_sign_sum {q d : ℕ} (T : Tensor q d) (k : Fin d → Site q) :
    evenCoeff T k = (∑ s : Fin d → Bool, spectralCoeff T (signedFreq k s)) / 2^d := by
  classical
  have hw (a i : Site q) : cosineWave a i =
      (∑ b : Bool, ZMod.stdAddChar ((if b then -a else a) * i)) / 2 := by
    simp [cosineWave, add_comm]
  unfold evenCoeff spectralCoeff mixedContraction signedFreq
  simp only [hw, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.prod_sum, mul_div_assoc']
  rw [← Finset.sum_div, Finset.sum_comm]
  congr 1
  simp only [Finset.mul_sum]

/-- Resonance only asks for a choice of signs, with repeated slots retained. -/
def freqResonant {q d : ℕ} (k : Fin d → Site q) : Prop :=
  ∃ s : Fin d → Bool, ∑ j, signedFreq k s j = 0

theorem evenCoeff_zero_of_nonresonant {q d : ℕ} {T : Tensor q d}
    (ht : ∀ (s : Site q) I, T (fun j => I j + s) = T I)
    {k : Fin d → Site q} (h : ¬freqResonant k) : evenCoeff T k = 0 := by
  rw [evenCoeff_eq_sign_sum]
  have hz (s : Fin d → Bool) : spectralCoeff T (signedFreq k s) = 0 :=
    spectralCoeff_zero_of_sum_ne ht (fun h0 => h ⟨s, h0⟩)
  simp [hz]

/-- If all resonant lifts of this absolute tuple have the same coefficient, a
zero cosine coefficient forces that complex Fourier coefficient to vanish. -/
theorem spectralCoeff_zero_of_evenCoeff_zero {q d : ℕ} {T : Tensor q d}
    (ht : ∀ (s : Site q) I, T (fun j => I j + s) = T I)
    {k : Fin d → Site q} (he : evenCoeff T k = 0)
    (hs : ∀ s : Fin d → Bool, (∑ j, signedFreq k s j) = 0 →
      spectralCoeff T (signedFreq k s) = spectralCoeff T k) : spectralCoeff T k = 0 := by
  classical
  by_cases hk : ∑ j, k j = 0
  · let good := Finset.univ.filter (fun s : Fin d → Bool => ∑ j, signedFreq k s j = 0)
    have hcard : 0 < good.card := by
      apply Finset.card_pos.mpr
      exact ⟨fun _ => false, by simpa [good, signedFreq] using hk⟩
    have hval (s : Fin d → Bool) : spectralCoeff T (signedFreq k s) =
        if ∑ j, signedFreq k s j = 0 then spectralCoeff T k else 0 := by
      split_ifs with h
      · exact hs _ h
      · exact spectralCoeff_zero_of_sum_ne ht h
    rw [evenCoeff_eq_sign_sum, div_eq_zero_iff] at he
    have hz := he.resolve_right (pow_ne_zero _ (by norm_num))
    simp_rw [hval] at hz
    rw [← Finset.sum_filter] at hz
    change ∑ _ ∈ good, spectralCoeff T k = 0 at hz
    rw [Finset.sum_const, nsmul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast hcard.ne')
  · exact spectralCoeff_zero_of_sum_ne ht hk

/-- Testing every slot with a centered cosine takes the Boolean finite difference
of its ordered cosine coefficients. -/
theorem cosine_difference {q d : ℕ} (T : Tensor q d) (k : Fin d → Site q) :
    mixedContraction T (fun j i => cosineWave (k j) i - cosineWave 0 i) =
    ∑ b : Fin d → Bool, (∏ j, if b j then (1 : ℂ) else -1) *
      evenCoeff T (fun j => if b j then k j else 0) := by
  classical
  let c (b : Bool) : ℂ := if b then 1 else -1
  have h (j : Fin d) (i : Site q) : cosineWave (k j) i - cosineWave 0 i =
      ∑ b : Bool, c b * cosineWave (if b then k j else 0) i := by
    simp [c, sub_eq_add_neg]
  unfold evenCoeff mixedContraction
  simp_rw [h, Fintype.prod_sum, Finset.mul_sum, Finset.prod_mul_distrib]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro I _
  dsimp [c]
  ring
/-- Through degree four, cosine coefficients on the entire even space detect
an invariant time tensor. Each resonant sign lift contributes the same value. -/
theorem eq_zero_of_evenCoeff {T : Tensor q d} (hT : T ∈ invariantSpace q d)
    (hd : d ≤ 4) (h : ∀ k, evenCoeff T k = 0) : T = 0 := by
  apply eq_zero_of_spectralCoeff_zero
  intro k
  by_cases hk : ∑ j, k j = 0
  · apply spectralCoeff_zero_of_evenCoeff_zero (fun s I => hT.2.1 I s) (h k)
    intro b hb
    obtain ⟨σ, hs | hs⟩ := signed_freq_unique hd hk hb (fun j => by
      cases hbj : b j <;> simp [signedFreq, hbj])
    · rw [hs, spectralCoeff_perm (fun σ I => hT.1 I σ)]
    · change signedFreq k b = fun j => -((k ∘ σ) j) at hs
      rw [hs, spectralCoeff_neg hT.2.2, spectralCoeff_perm (fun σ I => hT.1 I σ)]
  · exact spectralCoeff_zero_of_sum_ne (fun s I => hT.2.1 I s) hk

/-- Every kernel tensor satisfies the polarized DC-elimination equation at
each ordered tuple of frequencies. -/
theorem kernel_difference {T : Tensor q d} (h : push q d T = 0) (k : Fin d → Site q) :
    (∑ b : Fin d → Bool, (∏ j, if b j then (1 : ℂ) else -1) *
      evenCoeff T (fun j => if b j then k j else 0)) = 0 := by
  rw [← cosine_difference]
  choose y hy using fun j => cosineWave_sub_dc_mem_foldDual (k j)
  have htest := (push_zero_iff_foldDual T).mp h y
  simpa only [hy] using htest

end
end Tier1C
