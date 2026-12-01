import Tier1C.PMRABridge

namespace Tier1C
open scoped BigOperators
noncomputable section

variable {q : ℕ}

private abbrev c3 (T : Tensor q 3) (a b c : Site q) : ℂ := evenCoeff T ![a,b,c]

private theorem c3_swap₁ {T : Tensor q 3} (hT : T ∈ invariantSpace q 3) (a b c : Site q) :
    c3 T a b c = c3 T b a c := by
  have h := evenCoeff_perm (fun σ I => hT.1 I σ) (Equiv.swap 0 1) (![a,b,c] : Fin 3 → _)
  have hk : ![a,b,c] ∘ Equiv.swap (0 : Fin 3) 1 = ![b,a,c] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [hk] using h.symm

private theorem c3_swap₂ {T : Tensor q 3} (hT : T ∈ invariantSpace q 3) (a b c : Site q) :
    c3 T a b c = c3 T a c b := by
  have h := evenCoeff_perm (fun σ I => hT.1 I σ) (Equiv.swap 1 2) (![a,b,c] : Fin 3 → _)
  have hk : ![a,b,c] ∘ Equiv.swap (1 : Fin 3) 2 = ![a,c,b] := by
    funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  simpa only [hk] using h.symm

/-- The three-slot Boolean difference written in ordered coordinates. -/
private theorem c3_difference {T : Tensor q 3} (h : push q 3 T = 0) (a b c : Site q) :
    c3 T a b c - c3 T a b 0 - c3 T a 0 c - c3 T 0 b c +
      c3 T a 0 0 + c3 T 0 b 0 + c3 T 0 0 c - c3 T 0 0 0 = 0 := by
  have hz := kernel_difference h ![a,b,c]
  rw [← cosine_difference] at hz
  convert hz using 1
  simp only [c3, evenCoeff, mixedContraction, Fin.prod_univ_succ, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Finset.prod_empty, mul_one, Finset.univ_eq_empty,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro I _
  ring

private theorem c3_support {T : Tensor q 3} (hT : T ∈ invariantSpace q 3) (a b c : Site q)
    (hh : ∀ x ∈ ({a, -a} : Finset _), ∀ y ∈ ({b, -b} : Finset _),
      ∀ z ∈ ({c, -c} : Finset _), x + y + z ≠ 0) : c3 T a b c = 0 := by
  apply evenCoeff_zero_of_nonresonant (fun s I => hT.2.1 I s)
  rintro ⟨s, hs⟩
  have hmem (i : Fin 3) : signedFreq ![a,b,c] s i ∈
      ({(![a,b,c] : Fin 3 → _) i, -(![a,b,c] : Fin 3 → _) i} : Finset _) := by
    cases hi : s i <;> simp [signedFreq, hi]
  apply hh _ (hmem 0) _ (hmem 1) _ (hmem 2)
  simpa [Fin.sum_univ_succ, add_assoc] using hs

private theorem c3_single {T : Tensor q 3} (hT : T ∈ invariantSpace q 3)
    {a : Site q} (ha : a ≠ 0) : c3 T a 0 0 = 0 := by
  apply c3_support hT
  simpa using ha

private theorem c3_pair {T : Tensor q 3} (hT : T ∈ invariantSpace q 3)
    {a b : Site q} (h₁ : b ≠ a) (h₂ : b ≠ -a) : c3 T a b 0 = 0 := by
  apply c3_support hT
  simp only [Finset.mem_insert, Finset.mem_singleton, neg_zero, or_self]
  rintro _ (rfl | rfl) _ (rfl | rfl) _ rfl hz <;>
    first | exact h₁ (by linear_combination hz) | exact h₁ (by linear_combination -hz)
          | exact h₂ (by linear_combination hz) | exact h₂ (by linear_combination -hz)

private theorem c3_iij {T : Tensor q 3} (hT : T ∈ invariantSpace q 3)
    {i j : Site q} (h₀ : j ≠ 0) (h₁ : j ≠ i+i) (h₂ : j ≠ -(i+i)) :
    c3 T i i j = 0 := by
  apply c3_support hT
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro _ (rfl | rfl) _ (rfl | rfl) _ (rfl | rfl) hz <;>
    first | exact h₀ (by linear_combination hz) | exact h₀ (by linear_combination -hz)
          | exact h₁ (by linear_combination hz) | exact h₁ (by linear_combination -hz)
          | exact h₂ (by linear_combination hz) | exact h₂ (by linear_combination -hz)

private theorem c3_diag_aux {T : Tensor q 3} (hT : T ∈ invariantSpace q 3)
    (hq : 3 ≤ q) (h : push q 3 T = 0) {i : Site q} (hi : i ≠ 0) :
    c3 T i i 0 = -c3 T 0 0 0 := by
  classical
  let F : Finset (Site q) := {0,i,-i,i+i,-(i+i)}
  have hcard : F.card ≤ 5 := by
    dsimp [F]
    grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le,
      Finset.card_insert_le, Finset.card_singleton]
  have hlt : F.card < Fintype.card (Site q) := by rw [ZMod.card]; omega
  have hex : ∃ j, j ∉ F := by
    by_contra! hn
    have heq : F = Finset.univ := Finset.eq_univ_of_forall hn
    simp [heq] at hlt
  obtain ⟨j,hj⟩ := hex
  simp only [F, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  obtain ⟨j0,ji,jni,j2,jn2⟩ := hj
  have he := c3_difference h i i j
  have hpair := c3_pair hT ji jni
  have hs := c3_single hT hi
  have ht := c3_single hT j0
  rw [c3_iij hT j0 j2 jn2, c3_swap₂ hT i 0 j, hpair, c3_swap₁ hT 0 i j,
    c3_swap₂ hT i 0 j, hpair, hs, c3_swap₁ hT 0 i 0, hs,
    c3_swap₂ hT 0 0 j, c3_swap₁ hT 0 j 0, ht] at he
  linear_combination -he

private theorem cubic_kernel {T : Tensor q 3} (hq : 3 ≤ q) (hT : T ∈ invariantSpace q 3)
    (h : push q 3 T = 0) : T = 0 := by
  have hone : (1 : Site q) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 1 (2*q+1)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hthree : (3 : Site q) ≠ 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff 3 (2*q+1)).not.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have h111 : c3 T 1 1 1 = 0 := by
    apply c3_iij hT hone
    · intro hh; exact hone (by linear_combination -hh)
    · intro hh; exact hthree (by linear_combination hh)
  have hd := c3_diag_aux hT hq h hone
  have he := c3_difference h 1 1 1
  have hs := c3_single hT hone
  rw [h111, c3_swap₁ hT 0 1 1, c3_swap₂ hT 1 0 1, hd, hs,
    c3_swap₁ hT 0 1 0, hs, c3_swap₂ hT 0 0 1, c3_swap₁ hT 0 1 0, hs] at he
  have hdc : c3 T 0 0 0 = 0 := by linear_combination he / 2
  have hsingle (a : Site q) : c3 T a 0 0 = 0 := by
    by_cases ha : a = 0
    · simpa [ha] using hdc
    · exact c3_single hT ha
  have hdiag (a : Site q) : c3 T a a 0 = 0 := by
    by_cases ha : a = 0
    · simpa [ha] using hdc
    · simpa [hdc] using c3_diag_aux hT hq h ha
  have hpair (a b : Site q) : c3 T a b 0 = 0 := by
    by_cases h₁ : b = a
    · simpa [h₁] using hdiag a
    by_cases h₂ : b = -a
    · subst b
      have hb := evenCoeff_signedFreq T (![a,a,0] : Fin 3 → Site q) ![false,true,false]
      have hid : signedFreq (![a,a,0] : Fin 3 → Site q) ![false,true,false] = ![a,-a,0] := by
        funext j; fin_cases j <;> rfl
      rw [hid] at hb
      exact hb.trans (hdiag a)
    · exact c3_pair hT h₁ h₂
  apply eq_zero_of_evenCoeff hT (by decide)
  intro k
  have hk : k = ![k 0,k 1,k 2] := by funext j; fin_cases j <;> rfl
  rw [hk]
  have e := c3_difference h (k 0) (k 1) (k 2)
  rw [c3_swap₁ hT 0 (k 1) (k 2), c3_swap₂ hT (k 1) 0 (k 2), c3_swap₂ hT (k 0) 0 (k 2),
    c3_swap₁ hT 0 (k 1) 0, c3_swap₂ hT 0 0 (k 2), c3_swap₁ hT 0 (k 2) 0] at e
  simpa only [hpair, hsingle, hdc, sub_zero, add_zero] using e

/-- All odd lengths of at least seven preserve the complete invariant cubic tensor. -/
theorem cubic_injective {q : ℕ} (hq : 3 ≤ q) : Function.Injective (invariantPush q 3) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T h
  exact Subtype.ext (cubic_kernel hq T.property h)


/-- Fix the sign on the last positive frequency. Global negation preserves zero sum. -/
def triRes {q : ℕ} (a b c : Fin q) : Prop :=
  ∃ i j : Bool, signedSite a i + signedSite b j + positiveSite c = 0

def quadRes {q : ℕ} (a b c d : Fin q) : Prop :=
  ∃ i j k : Bool, signedSite a i + signedSite b j + signedSite c k + positiveSite d = 0

instance {q : ℕ} (a b c : Fin q) : Decidable (triRes a b c) := by unfold triRes; infer_instance
instance {q : ℕ} (a b c d : Fin q) : Decidable (quadRes a b c d) := by unfold quadRes; infer_instance

def pairEntry {q : ℕ} (B : Fin q → ℂ) (a b : Fin q) : ℂ := if a = b then B a else 0

/-- Coefficients with four, two, or one DC slots in the polarized restriction. -/
structure QuarticReduction (q : ℕ) where
  A : ℂ
  B : Fin q → ℂ
  C : Fin q → Fin q → Fin q → ℂ
  swap12 : ∀ a b c, C a b c = C b a c
  swap23 : ∀ a b c, C a b c = C a c b
  c_zero : ∀ a b c, ¬ triRes a b c → C a b c = 0
  row : ∀ a b c d, ¬ quadRes a b c d →
    A + pairEntry B a b + pairEntry B a c + pairEntry B a d +
      pairEntry B b c + pairEntry B b d + pairEntry B c d -
      C a b c - C a b d - C a c d - C b c d = 0

def QuarticReduction.Vanishes {q : ℕ} (R : QuarticReduction q) : Prop :=
  R.A = 0 ∧ (∀ i, R.B i = 0) ∧ (∀ a b c, R.C a b c = 0)


private def quarticEntry {q : ℕ} (T : Tensor q 4) (a b c d : Site q) : ℂ :=
  evenCoeff T ![a,b,c,d]

private theorem quartic_mask {q : ℕ} {T : Tensor q 4} (h : push q 4 T = 0)
    (a b c d : Site q) :
    quarticEntry T 0 0 0 0 - quarticEntry T 0 0 0 d - quarticEntry T 0 0 c 0 + quarticEntry T 0 0 c d - quarticEntry T 0 b 0 0 + quarticEntry T 0 b 0 d + quarticEntry T 0 b c 0 - quarticEntry T 0 b c d - quarticEntry T a 0 0 0 + quarticEntry T a 0 0 d + quarticEntry T a 0 c 0 - quarticEntry T a 0 c d + quarticEntry T a b 0 0 - quarticEntry T a b 0 d - quarticEntry T a b c 0 + quarticEntry T a b c d = 0 := by
  let masks : Fin 16 → Fin 4 → Bool := ![![false,false,false,false],![false,false,false,true],![false,false,true,false],![false,false,true,true],![false,true,false,false],![false,true,false,true],![false,true,true,false],![false,true,true,true],![true,false,false,false],![true,false,false,true],![true,false,true,false],![true,false,true,true],![true,true,false,false],![true,true,false,true],![true,true,true,false],![true,true,true,true]]
  let e := Equiv.ofBijective masks (by decide +revert)
  have hh := kernel_difference h ![a,b,c,d]
  rw [← e.sum_comp] at hh
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hh
  simp only [Fin.prod_univ_four] at hh
  have expand (k : Fin 4 → Site q) :
      evenCoeff T k = quarticEntry T (k 0) (k 1) (k 2) (k 3) := by
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [expand] at hh
  dsimp [e, masks, Equiv.ofBijective, Matrix.cons_val, Fin.succ] at hh
  linear_combination hh

private theorem quartic_swap0 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c d : Site q) : quarticEntry T a b c d = quarticEntry T b a c d := by
  have hh := evenCoeff_perm (T := T) (fun σ I => ht.1 I σ) (Equiv.swap (0 : Fin 4) 1) ![a,b,c,d]
  refine hh.symm.trans (congrArg (evenCoeff T) ?_)
  funext t
  fin_cases t <;> rfl

private theorem quartic_swap1 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c d : Site q) : quarticEntry T a b c d = quarticEntry T a c b d := by
  have hh := evenCoeff_perm (T := T) (fun σ I => ht.1 I σ) (Equiv.swap (1 : Fin 4) 2) ![a,b,c,d]
  refine hh.symm.trans (congrArg (evenCoeff T) ?_)
  funext t
  fin_cases t <;> rfl

private theorem quartic_swap2 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c d : Site q) : quarticEntry T a b c d = quarticEntry T a b d c := by
  have hh := evenCoeff_perm (T := T) (fun σ I => ht.1 I σ) (Equiv.swap (2 : Fin 4) 3) ![a,b,c,d]
  refine hh.symm.trans (congrArg (evenCoeff T) ?_)
  funext t
  fin_cases t <;> rfl

private theorem quartic_move_0001 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a : Site q) : quarticEntry T 0 0 0 a = quarticEntry T a 0 0 0 := by
  calc
    _ = quarticEntry T 0 0 a 0 := quartic_swap2 ht 0 0 0 a
    _ = quarticEntry T 0 a 0 0 := quartic_swap1 ht 0 0 a 0
    _ = quarticEntry T a 0 0 0 := quartic_swap0 ht 0 a 0 0

private theorem quartic_move_0010 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a : Site q) : quarticEntry T 0 0 a 0 = quarticEntry T a 0 0 0 := by
  calc
    _ = quarticEntry T 0 a 0 0 := quartic_swap1 ht 0 0 a 0
    _ = quarticEntry T a 0 0 0 := quartic_swap0 ht 0 a 0 0

private theorem quartic_move_0011 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Site q) : quarticEntry T 0 0 a b = quarticEntry T a b 0 0 := by
  calc
    _ = quarticEntry T 0 a 0 b := quartic_swap1 ht 0 0 a b
    _ = quarticEntry T a 0 0 b := quartic_swap0 ht 0 a 0 b
    _ = quarticEntry T a 0 b 0 := quartic_swap2 ht a 0 0 b
    _ = quarticEntry T a b 0 0 := quartic_swap1 ht a 0 b 0

private theorem quartic_move_0100 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a : Site q) : quarticEntry T 0 a 0 0 = quarticEntry T a 0 0 0 := by
  calc
    _ = quarticEntry T a 0 0 0 := quartic_swap0 ht 0 a 0 0

private theorem quartic_move_0101 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Site q) : quarticEntry T 0 a 0 b = quarticEntry T a b 0 0 := by
  calc
    _ = quarticEntry T a 0 0 b := quartic_swap0 ht 0 a 0 b
    _ = quarticEntry T a 0 b 0 := quartic_swap2 ht a 0 0 b
    _ = quarticEntry T a b 0 0 := quartic_swap1 ht a 0 b 0

private theorem quartic_move_0110 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Site q) : quarticEntry T 0 a b 0 = quarticEntry T a b 0 0 := by
  calc
    _ = quarticEntry T a 0 b 0 := quartic_swap0 ht 0 a b 0
    _ = quarticEntry T a b 0 0 := quartic_swap1 ht a 0 b 0

private theorem quartic_move_0111 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c : Site q) : quarticEntry T 0 a b c = quarticEntry T a b c 0 := by
  calc
    _ = quarticEntry T a 0 b c := quartic_swap0 ht 0 a b c
    _ = quarticEntry T a b 0 c := quartic_swap1 ht a 0 b c
    _ = quarticEntry T a b c 0 := quartic_swap2 ht a b 0 c

private theorem quartic_move_1001 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Site q) : quarticEntry T a 0 0 b = quarticEntry T a b 0 0 := by
  calc
    _ = quarticEntry T a 0 b 0 := quartic_swap2 ht a 0 0 b
    _ = quarticEntry T a b 0 0 := quartic_swap1 ht a 0 b 0

private theorem quartic_move_1010 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Site q) : quarticEntry T a 0 b 0 = quarticEntry T a b 0 0 := by
  calc
    _ = quarticEntry T a b 0 0 := quartic_swap1 ht a 0 b 0

private theorem quartic_move_1011 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c : Site q) : quarticEntry T a 0 b c = quarticEntry T a b c 0 := by
  calc
    _ = quarticEntry T a b 0 c := quartic_swap1 ht a 0 b c
    _ = quarticEntry T a b c 0 := quartic_swap2 ht a b 0 c

private theorem quartic_move_1101 {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c : Site q) : quarticEntry T a b 0 c = quarticEntry T a b c 0 := by
  calc
    _ = quarticEntry T a b c 0 := quartic_swap2 ht a b 0 c

private theorem quartic_polarized {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (h : push q 4 T = 0) (a b c d : Site q) :
    quarticEntry T 0 0 0 0 - quarticEntry T d 0 0 0 - quarticEntry T c 0 0 0 + quarticEntry T c d 0 0 - quarticEntry T b 0 0 0 + quarticEntry T b d 0 0 + quarticEntry T b c 0 0 - quarticEntry T b c d 0 - quarticEntry T a 0 0 0 + quarticEntry T a d 0 0 + quarticEntry T a c 0 0 - quarticEntry T a c d 0 + quarticEntry T a b 0 0 - quarticEntry T a b d 0 - quarticEntry T a b c 0 + quarticEntry T a b c d = 0 := by
  simpa only [quartic_move_0001 ht, quartic_move_0010 ht, quartic_move_0011 ht, quartic_move_0100 ht, quartic_move_0101 ht, quartic_move_0110 ht, quartic_move_0111 ht, quartic_move_1001 ht, quartic_move_1010 ht, quartic_move_1011 ht, quartic_move_1101 ht] using quartic_mask h a b c d

private theorem singleton_entry {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a : Fin q) : quarticEntry T (positiveSite a) 0 0 0 = 0 := by
  apply evenCoeff_zero_of_nonresonant (fun s I => ht.2.1 I s)
  rintro ⟨s,hs⟩
  simp [Fin.sum_univ_four, signedFreq] at hs
  split at hs <;> simp_all [positiveSite_ne_zero]

private theorem paired_entry {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b : Fin q) : quarticEntry T (positiveSite a) (positiveSite b) 0 0 =
      pairEntry (fun i => quarticEntry T (positiveSite i) (positiveSite i) 0 0) a b := by
  unfold pairEntry
  split_ifs with h
  · subst b; rfl
  apply evenCoeff_zero_of_nonresonant (fun s I => ht.2.1 I s)
  rintro ⟨s,hs⟩
  cases h0 : s 0 <;> cases h1 : s 1 <;>
    simp [Fin.sum_univ_four, signedFreq, h0, h1] at hs
  all_goals first
    | exact (neg_positiveSite_ne_positiveSite a b) (neg_eq_of_add_eq_zero_right hs)
    | exact (neg_positiveSite_ne_positiveSite b a) (neg_eq_of_add_eq_zero_left hs).symm
    | exact h (positiveSite_inj.mp (by linear_combination hs))
    | exact h (positiveSite_inj.mp (by linear_combination -hs))
    | exact (neg_positiveSite_ne_positiveSite a b) (by linear_combination -hs)
    | exact (neg_positiveSite_ne_positiveSite a b) (by linear_combination hs)

private theorem signedSite_not {q : ℕ} (a : Fin q) (b : Bool) :
    signedSite a (!b) = - signedSite a b := by cases b <;> simp [signedSite]

private theorem triple_entry {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c : Fin q) (h : ¬ triRes a b c) :
    quarticEntry T (positiveSite a) (positiveSite b) (positiveSite c) 0 = 0 := by
  apply evenCoeff_zero_of_nonresonant (fun s I => ht.2.1 I s)
  rintro ⟨s,hs⟩
  apply h
  have hz : signedSite a (s 0) + signedSite b (s 1) + signedSite c (s 2) = 0 := by
    simpa [Fin.sum_univ_four, signedFreq, signedSite, positiveSite] using hs
  cases hlast : s 2 with
  | false =>
    refine ⟨s 0, s 1, ?_⟩
    rw [hlast] at hz
    exact hz
  | true =>
    refine ⟨!(s 0), !(s 1), ?_⟩
    rw [hlast] at hz
    simp only [signedSite_not]
    change signedSite a (s 0) + signedSite b (s 1) + -positiveSite c = 0 at hz
    linear_combination -hz

private theorem quartet_entry {q : ℕ} {T : Tensor q 4} (ht : T ∈ invariantSpace q 4)
    (a b c d : Fin q) (h : ¬ quadRes a b c d) :
    quarticEntry T (positiveSite a) (positiveSite b) (positiveSite c) (positiveSite d) = 0 := by
  apply evenCoeff_zero_of_nonresonant (fun s I => ht.2.1 I s)
  rintro ⟨s,hs⟩
  apply h
  have hz : signedSite a (s 0) + signedSite b (s 1) + signedSite c (s 2) + signedSite d (s 3) = 0 := by
    simpa [Fin.sum_univ_four, signedFreq, signedSite, positiveSite] using hs
  cases hlast : s 3 with
  | false =>
    refine ⟨s 0, s 1, s 2, ?_⟩
    rw [hlast] at hz
    exact hz
  | true =>
    refine ⟨!(s 0), !(s 1), !(s 2), ?_⟩
    rw [hlast] at hz
    simp only [signedSite_not]
    change signedSite a (s 0) + signedSite b (s 1) + signedSite c (s 2) + -positiveSite d = 0 at hz
    linear_combination -hz

private def kernelReduction {q : ℕ} (T : Tensor q 4) (ht : T ∈ invariantSpace q 4)
    (h : push q 4 T = 0) : QuarticReduction q where
  A := quarticEntry T 0 0 0 0
  B a := quarticEntry T (positiveSite a) (positiveSite a) 0 0
  C a b c := quarticEntry T (positiveSite a) (positiveSite b) (positiveSite c) 0
  swap12 _ _ _ := quartic_swap0 ht _ _ _ _
  swap23 _ _ _ := quartic_swap1 ht _ _ _ _
  c_zero := triple_entry ht
  row a b c d hnr := by
    have hr := quartic_polarized ht h (positiveSite a) (positiveSite b) (positiveSite c) (positiveSite d)
    simp only [quartet_entry ht a b c d hnr, singleton_entry ht,
      paired_entry ht a b, paired_entry ht a c, paired_entry ht a d,
      paired_entry ht b c, paired_entry ht b d, paired_entry ht c d] at hr
    linear_combination hr

/-- Choose an unsigned frequency without changing the time-domain cosine test. -/
private theorem cosine_representative {q : ℕ} (k : Site q) :
    ∃ a : Site q, (a = 0 ∨ ∃ i : Fin q, a = positiveSite i) ∧
      cosineWave k = cosineWave a := by
  obtain ⟨x, rfl⟩ := (indexedSiteEquiv q).surjective k
  rcases x with _ | (i | i)
  · exact ⟨0, Or.inl rfl, rfl⟩
  · exact ⟨positiveSite i, Or.inr ⟨i, rfl⟩, rfl⟩
  · exact ⟨positiveSite i, Or.inr ⟨i, rfl⟩, funext (wave_neg _)⟩

/-- Vanishing of the polarized DC columns forces every ordered coefficient of
the original invariant time tensor to vanish. -/
theorem quartic_injective_of_reduction {q : ℕ}
    (hred : ∀ R : QuarticReduction q, R.Vanishes) :
    Function.Injective (invariantPush q 4) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro T h
  let U : Tensor q 4 := T
  have ht : U ∈ invariantSpace q 4 := T.property
  have hz : push q 4 U = 0 := h
  obtain ⟨hA,hB,hC⟩ := hred (kernelReduction U ht hz)
  change quarticEntry U 0 0 0 0 = 0 at hA
  change ∀ i, quarticEntry U (positiveSite i) (positiveSite i) 0 0 = 0 at hB
  change ∀ i j k, quarticEntry U (positiveSite i) (positiveSite j) (positiveSite k) 0 = 0 at hC
  have h2 (i j : Fin q) : quarticEntry U (positiveSite i) (positiveSite j) 0 0 = 0 := by
    rw [paired_entry ht]
    simp [pairEntry,hB]
  have h4 (i j k l : Fin q) :
      quarticEntry U (positiveSite i) (positiveSite j) (positiveSite k) (positiveSite l) = 0 := by
    simpa only [hA, singleton_entry ht, h2, hC, zero_sub, sub_zero, zero_add, add_zero, neg_zero]
      using quartic_polarized ht hz (positiveSite i) (positiveSite j) (positiveSite k) (positiveSite l)
  apply Subtype.ext
  change U = 0
  apply eq_zero_of_evenCoeff ht (by decide)
  intro k
  obtain ⟨a,ha,hca⟩ := cosine_representative (k 0)
  obtain ⟨b,hb,hcb⟩ := cosine_representative (k 1)
  obtain ⟨c,hc,hcc⟩ := cosine_representative (k 2)
  obtain ⟨d,hd,hcd⟩ := cosine_representative (k 3)
  have he : evenCoeff U k = quarticEntry U a b c d := by
    apply congrArg (mixedContraction U)
    funext j
    fin_cases j
    · exact hca
    · exact hcb
    · exact hcc
    · exact hcd
  rw [he]
  rcases ha with rfl | ⟨i,rfl⟩ <;> rcases hb with rfl | ⟨j,rfl⟩ <;>
    rcases hc with rfl | ⟨k,rfl⟩ <;> rcases hd with rfl | ⟨l,rfl⟩ <;>
    simp only [quartic_move_0001 ht, quartic_move_0010 ht, quartic_move_0011 ht,
      quartic_move_0100 ht, quartic_move_0101 ht, quartic_move_0110 ht, quartic_move_0111 ht,
      quartic_move_1001 ht, quartic_move_1010 ht, quartic_move_1011 ht, quartic_move_1101 ht,
      hA, singleton_entry ht, h2, hC, h4]

private def freqTag {q : ℕ} (x : Site q) : ℕ := min x.val (-x).val

private theorem large_avoid {q : ℕ} (F : List (Site q)) (h : F.length < q) :
    ∃ i : Fin q, ∀ z ∈ F, positiveSite i ≠ z ∧ positiveSite i ≠ -z := by
  classical
  let S := (F.map freqTag).toFinset
  let p (i : Fin q) := i.val + 1
  have ht (i : Fin q) : freqTag (positiveSite i) = p i := by
    simp only [freqTag, positiveSite_val, neg_positiveSite_val, p]
    omega
  have hi : Function.Injective p := fun i j h => Fin.ext (by simpa [p] using h)
  have hc : (Finset.univ.image p).card = q := by
    rw [Finset.card_image_of_injective _ hi]; simp
  have hs : S.card < q := by
    apply lt_of_le_of_lt (List.toFinset_card_le _)
    simpa using h
  have hns : ¬Finset.univ.image p ⊆ S := fun hsub => by
    have := Finset.card_le_card hsub
    omega
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hns
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  refine ⟨i, fun z hz => ?_⟩
  have hh : freqTag z ∈ S := by simpa [S] using List.mem_map_of_mem (f := freqTag) hz
  have hne : freqTag (positiveSite i) ≠ freqTag z := by rw [ht]; exact fun hh' => hj' (hh' ▸ hh)
  constructor
  · exact fun he => hne (congrArg freqTag he)
  · intro he
    apply hne
    rw [he]
    simp [freqTag, min_comm]

private def liftSign {q : ℕ} (a : Fin q) (s : Bool) : ℤ :=
  if s then -(a.val + 1 : ℤ) else a.val + 1

private theorem cast_liftSign {q : ℕ} (a : Fin q) (s : Bool) :
    (liftSign a s : Site q) = signedSite a s := by cases s <;> simp [liftSign, signedSite]

private theorem large_nonres3 {q : ℕ} {a b c : Fin q}
    (h₁ : a.val+1 + (b.val+1) < c.val+1)
    (h₂ : a.val+1 + (b.val+1) + (c.val+1) < 2*q+1) : ¬triRes a b c := by
  rintro ⟨i,j,h⟩
  let z : ℤ := liftSign a i + liftSign b j + (c.val+1 : ℤ)
  have hh : (z : Site q) = 0 := by simpa [z, cast_liftSign, positiveSite] using h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  have hz : 0 < z ∧ z < ((2*q+1 : ℕ) : ℤ) := by
    cases i <;> cases j <;> dsimp [z, liftSign] <;> omega
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt hz.1.le hz.2 hd
  omega

private theorem large_nonres4 {q : ℕ} {a b c d : Fin q}
    (h₁ : a.val+1 + (b.val+1) + (c.val+1) < d.val+1)
    (h₂ : a.val+1 + (b.val+1) + (c.val+1) + (d.val+1) < 2*q+1) : ¬quadRes a b c d := by
  rintro ⟨i,j,k,h⟩
  let z : ℤ := liftSign a i + liftSign b j + liftSign c k + (d.val+1 : ℤ)
  have hh : (z : Site q) = 0 := by simpa [z, cast_liftSign, positiveSite] using h
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
  have hz : 0 < z ∧ z < ((2*q+1 : ℕ) : ℤ) := by
    cases i <;> cases j <;> cases k <;> dsimp [z, liftSign] <;> omega
  have := Int.eq_zero_of_dvd_of_nonneg_of_lt hz.1.le hz.2 hd
  omega

private theorem large_A {q : ℕ} (hq : 13 ≤ q) (R : QuarticReduction q) : R.A = 0 := by
  let a : Fin q := ⟨0, by omega⟩
  let b : Fin q := ⟨1, by omega⟩
  let c : Fin q := ⟨3, by omega⟩
  let d : Fin q := ⟨7, by omega⟩
  have h := R.row a b c d (large_nonres4 (by norm_num [a,b,c,d]) (by dsimp [a,b,c,d]; omega))
  rw [R.c_zero _ _ _ (large_nonres3 (by norm_num [a,b,c,d]) (by dsimp [a,b,c]; omega)),
      R.c_zero _ _ _ (large_nonres3 (by norm_num [a,b,c,d]) (by dsimp [a,b,d]; omega)),
      R.c_zero _ _ _ (large_nonres3 (by norm_num [a,b,c,d]) (by dsimp [a,c,d]; omega)),
      R.c_zero _ _ _ (large_nonres3 (by norm_num [a,b,c,d]) (by dsimp [b,c,d]; omega))] at h
  simpa [pairEntry,a,b,c,d] using h

private theorem large_signedSite {q : ℕ} (a : Fin q) (b : Bool) :
    signedSite a b = if b then -positiveSite a else positiveSite a := rfl

private theorem large_tri {q : ℕ} {a b c : Fin q} (h : triRes a b c) :
    let x := positiveSite a
    let y := positiveSite b
    let z := positiveSite c
    z = x+y ∨ z = -(x+y) ∨ z = x-y ∨ z = -(x-y) := by
  dsimp only
  rcases h with ⟨i,j,h⟩
  cases i <;> cases j <;> simp only [large_signedSite, Bool.false_eq_true, if_false, if_true] at h <;> grind

private theorem large_quad {q : ℕ} {a b c d : Fin q} (h : quadRes a b c d) :
    let x := positiveSite a
    let y := positiveSite b
    let z := positiveSite c
    let u := positiveSite d
    u = x+y+z ∨ u = -(x+y+z) ∨ u = x+y-z ∨ u = -(x+y-z) ∨
    u = x-y+z ∨ u = -(x-y+z) ∨ u = x-y-z ∨ u = -(x-y-z) := by
  dsimp only
  rcases h with ⟨i,j,k,h⟩
  cases i <;> cases j <;> cases k <;> simp only [large_signedSite, Bool.false_eq_true, if_false, if_true] at h <;> grind

private theorem large_B {q : ℕ} (hq : 13 ≤ q) (R : QuarticReduction q)
    (hA : R.A = 0) (i : Fin q) : R.B i = 0 := by
  let x := positiveSite i
  obtain ⟨j,hj⟩ := large_avoid [x,x+x] (by change 2 < q; omega)
  let y := positiveSite j
  obtain ⟨k,hk⟩ := large_avoid [x,y,x+x,x+y,x-y,x+x+y,x+x-y] (by change 7 < q; omega)
  simp only [List.forall_mem_cons] at hj hk
  dsimp [x,y] at hj hk
  have hij : i ≠ j := fun he => hj.1.1 (congrArg positiveSite he.symm)
  have hik : i ≠ k := fun he => hk.1.1 (congrArg positiveSite he.symm)
  have hjk : j ≠ k := fun he => hk.2.1.1 (congrArg positiveSite he.symm)
  have hiij : ¬triRes i i j := by
    intro hh
    have hh' := large_tri hh
    have hn := positiveSite_ne_zero j
    grind only
  have hiik : ¬triRes i i k := by
    intro hh
    have hh' := large_tri hh
    have hn := positiveSite_ne_zero k
    grind only
  have hijk : ¬triRes i j k := by
    intro hh
    have hh' := large_tri hh
    grind only
  have hq4 : ¬quadRes i i j k := by
    intro hh
    have hh' := large_quad hh
    grind only
  have h := R.row i i j k hq4
  simpa [hA, pairEntry, hij, hik, hjk, R.c_zero _ _ _ hiij,
    R.c_zero _ _ _ hiik, R.c_zero _ _ _ hijk] using h

/-- For a resonant triple the possible nonzero signed sums of all three slots
are exactly among the three doubled frequencies up to sign. -/
private theorem large_C {q : ℕ} (hq : 13 ≤ q) (R : QuarticReduction q)
    (hA : R.A = 0) (hB : ∀ i, R.B i = 0) (a b c : Fin q) : R.C a b c = 0 := by
  by_cases hr : triRes a b c
  · let x := positiveSite a
    let y := positiveSite b
    let z := positiveSite c
    obtain ⟨t,ht⟩ := large_avoid [x,y,z,x+y,x-y,x+z,x-z,y+z,y-z,x+x,y+y,z+z]
      (by change 12 < q; omega)
    simp only [List.forall_mem_cons] at ht
    dsimp [x,y,z] at ht
    have h₁ : ¬triRes a b t := by
      intro hh
      have hh' := large_tri hh
      grind only
    have h₂ : ¬triRes a c t := by
      intro hh
      have hh' := large_tri hh
      grind only
    have h₃ : ¬triRes b c t := by
      intro hh
      have hh' := large_tri hh
      grind only
    have h₄ : ¬quadRes a b c t := by
      intro hh
      have hh' := large_quad hh
      have hr' := large_tri hr
      have hn := positiveSite_ne_zero t
      grind only
    have h := R.row a b c t h₄
    simpa [hA, pairEntry, hB, R.c_zero _ _ _ h₁, R.c_zero _ _ _ h₂,
      R.c_zero _ _ _ h₃] using h
  · exact R.c_zero _ _ _ hr

theorem quartic_large_reduction {q : ℕ} (hq : 13 ≤ q) (R : QuarticReduction q) :
    R.Vanishes := by
  have hA := large_A hq R
  have hB := large_B hq R hA
  exact ⟨hA, hB, large_C hq R hA hB⟩

/-- Delete unsupported triples in one polarized quartic coefficient equation. -/
private theorem boundaryRow {q : ℕ} (R : QuarticReduction q) (a b c d : Fin q)
    (h : ¬quadRes a b c d) :
    R.A + pairEntry R.B a b + pairEntry R.B a c + pairEntry R.B a d +
      pairEntry R.B b c + pairEntry R.B b d + pairEntry R.B c d -
      (if triRes a b c then R.C a b c else 0) - (if triRes a b d then R.C a b d else 0) -
      (if triRes a c d then R.C a c d else 0) - (if triRes b c d then R.C b c d else 0) = 0 := by
  have ht (i j k : Fin q) : (if triRes i j k then R.C i j k else 0) = R.C i j k := by
    split_ifs with e
    · rfl
    · exact (R.c_zero _ _ _ e).symm
  simpa only [ht] using R.row a b c d h

private theorem boundary_symmetry {q : ℕ} (R : QuarticReduction q)
    (h : ∀ a b c, a ≤ b → b ≤ c → R.C a b c = 0) : ∀ a b c, R.C a b c = 0 := by
  intro a b c
  rcases le_total a b with hab | hba
  · rcases le_total b c with hbc | hcb
    · exact h a b c hab hbc
    · rw [R.swap23]
      rcases le_total a c with hac | hca
      · exact h a c b hac hcb
      · rw [R.swap12]
        exact h c a b hca hab
  · rw [R.swap12]
    rcases le_total a c with hac | hca
    · exact h b a c hba hac
    · rw [R.swap23]
      rcases le_total b c with hbc | hcb
      · exact h b c a hbc hca
      · rw [R.swap12]
        exact h c b a hcb hba

-- Odd length 11. The 16 equations use the pivot rows of the audited minor.
private theorem boundary_5 (R : QuarticReduction 5) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - R.C 0 2 3 - R.C 0 2 3 - 0 - R.C 2 3 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - R.C 0 4 4 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 4 (by decide))
  have h6 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 4 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h8 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h9 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - R.C 0 3 4 - R.C 0 3 4 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 4 (by decide))
  have h10 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - R.C 1 3 4 - R.C 1 3 4 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 4 4 (by decide))
  have h11 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - R.C 0 3 4 - R.C 0 3 4 - R.C 0 4 4 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 4 (by decide))
  have h12 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 2 4 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 2 4 (by decide))
  have h13 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - R.C 1 1 3 - 0 - R.C 1 3 4 - R.C 1 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 3 4 (by decide))
  have h14 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - R.C 1 2 4 - R.C 1 2 4 - R.C 2 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 2 4 (by decide))
  have h15 : 4 * (R.A + R.B 1 + R.B 1 + 0 + R.B 1 + 0 + 0 - 0 - R.C 1 1 3 - R.C 1 1 3 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 1 3 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (h7 - h15) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h6 - h7 + h15) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h2 - h7 + h15) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h0 - 2 * h1 + 2 * h3 - h7 + h15) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h5 - 3 * h7 + 2 * h9 - 2 * h11 + 3 * h15) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (-h7 + 2 * h10 - 2 * h13 + 3 * h15) / 4
  have x6 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h6
  have x7 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 + h1 - h7 + h15
  have x8 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 - h7 + h8 + h15
  have x9 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h11
  have x10 : R.C 0 4 4 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 4 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h5 - h7 - h10 + h13
  have x11 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h2 + h15
  have x12 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h2 - h7 + h12 + h15
  have x13 : R.C 1 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h7 + h13
  have x14 : R.C 2 2 4 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 + h1 + h2 - h3 - h12 + h14
  have x15 : R.C 2 3 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 3 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h4 - h5 + h6 + h7 - h8 - h9 + h11 - h15
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 5 × Fin 5 × Fin 5) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 4), (1, 1, 3), (1, 2, 4), (1, 3, 4), (2, 2, 4), (2, 3, 3)]
    have cover : ∀ a b c : Fin 5, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 13. The 21 equations use the pivot rows of the audited minor.
private theorem boundary_6 (R : QuarticReduction 6) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - R.C 2 4 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - R.C 0 5 5 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 5 5 (by decide))
  have h7 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h8 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 4 (by decide))
  have h9 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h10 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h11 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 3 4 - 0 - R.C 0 4 5 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 5 (by decide))
  have h12 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - R.C 1 3 5 - R.C 1 3 5 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 5 5 (by decide))
  have h13 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h14 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h15 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - R.C 1 1 3 - 0 - R.C 1 3 5 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 3 5 (by decide))
  have h16 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 4 5 - R.C 1 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 4 5 (by decide))
  have h17 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 2 5 (by decide))
  have h18 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 3 5 - R.C 2 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 3 5 (by decide))
  have h19 : 4 * (R.A + 0 + 0 + 0 + R.B 4 + R.B 4 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 4 4 (by decide))
  have h20 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - R.C 0 3 4 - R.C 0 3 4 - R.C 3 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 4 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h8 + h10) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h8 - h10) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h2 + h8 - h10) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h0 - 2 * h1 + 2 * h3 + h8 - h10) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (2 * h4 + 3 * h8 - 3 * h10) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h8 - h10 + 2 * h19) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h8 - 3 * h10 + 2 * h12 + 2 * h13 - 2 * h15) / 4
  have x7 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h8
  have x8 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 + h1 + h8 - h10
  have x9 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h7 - h10
  have x10 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h9 - h10
  have x11 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h8 - h9 - 2 * h10 + h11
  have x12 : R.C 0 5 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 5 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h6 - h12 - h13 + h15
  have x13 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h2 + h8 - h10 + h13
  have x14 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h1 + 2 * h8 - 2 * h10 + h14
  have x15 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h15
  have x16 : R.C 1 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h2 + h8 - h10 + h16
  have x17 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 + h1 - h3 + h8 - h10 + h17
  have x18 : R.C 2 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h8 - 3 * h10 + h13 - h15 + h18
  have x19 : R.C 2 4 4 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 4 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h5 + h8 - h10 - h19
  have x20 : R.C 3 3 4 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 - h9 + h10 + h20
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 6 × Fin 6 × Fin 6) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 5), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 5), (2, 2, 5), (2, 3, 5), (2, 4, 4), (3, 3, 4)]
    have cover : ∀ a b c : Fin 6, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 15. The 27 equations use the pivot rows of the audited minor.
private theorem boundary_7 (R : QuarticReduction 7) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - R.C 2 5 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - R.C 0 6 6 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 6 6 (by decide))
  have h8 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h9 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 6 (by decide))
  have h10 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h11 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h12 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h13 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 5 6 (by decide))
  have h14 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 6 6 (by decide))
  have h15 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h16 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h17 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h18 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 4 6 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 4 6 (by decide))
  have h19 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 5 6 - R.C 1 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 5 6 (by decide))
  have h20 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h21 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 3 6 (by decide))
  have h22 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 2 4 - 0 - R.C 1 4 6 - R.C 2 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 4 6 (by decide))
  have h23 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - R.C 0 4 5 - R.C 0 4 5 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 5 5 (by decide))
  have h24 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 3 6 (by decide))
  have h25 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 3 4 - 0 - R.C 0 4 5 - R.C 3 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 5 (by decide))
  have h26 : 4 * (R.A + 0 + 0 + 0 + R.B 4 + R.B 4 + R.B 4 - 0 - 0 - 0 - R.C 4 4 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 4 4 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h9) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h9 + 2 * h10) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h9) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h9) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h9) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h9) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h9 + 2 * h10 - 2 * h12 + 2 * h23) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h9 + 2 * h14) / 4
  have x8 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h9 - h10
  have x9 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h9
  have x10 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h8 - h10
  have x11 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h10 + h11
  have x12 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h10 + h12
  have x13 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h9 + h13
  have x14 : R.C 0 6 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 6 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h7 - h14
  have x15 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h9 + h15
  have x16 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h9 + h16
  have x17 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h9 + h17
  have x18 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h9 + h18
  have x19 : R.C 1 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h9 + h19
  have x20 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h9 + h20
  have x21 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h9 + h21
  have x22 : R.C 2 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 + h1 + h2 - h16 - h18 + h22
  have x23 : R.C 2 5 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 5 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h6 - h10 + h12 - h23
  have x24 : R.C 3 3 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h24
  have x25 : R.C 3 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h9 + 2 * h10 - h11 - h12 + h25
  have x26 : R.C 4 4 4 = 0 := by
    apply fun h : (-4 : ℂ) * (R.C 4 4 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 - h5 + h9 + h26
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 7 × Fin 7 × Fin 7) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 6), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 6), (2, 2, 5), (2, 3, 6), (2, 4, 6), (2, 5, 5), (3, 3, 6), (3, 4, 5), (4, 4, 4)]
    have cover : ∀ a b c : Fin 7, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 17. The 33 equations use the pivot rows of the audited minor.
private theorem boundary_8 (R : QuarticReduction 8) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - R.C 2 6 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 6 6 (by decide))
  have h8 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - R.C 0 7 7 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 7 7 (by decide))
  have h9 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h10 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 7 (by decide))
  have h11 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h12 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h13 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h14 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 0 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 5 6 (by decide))
  have h15 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 6 7 (by decide))
  have h16 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 7 7 (by decide))
  have h17 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h18 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h19 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h20 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 6 (by decide))
  have h21 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 5 7 - R.C 1 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 5 7 (by decide))
  have h22 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 6 7 - R.C 1 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 6 7 (by decide))
  have h23 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h24 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 2 3 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 6 (by decide))
  have h25 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 2 4 - 0 - 0 - R.C 2 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 4 7 (by decide))
  have h26 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 5 7 - R.C 2 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 5 7 (by decide))
  have h27 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 6 6 (by decide))
  have h28 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 3 7 (by decide))
  have h29 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 4 7 (by decide))
  have h30 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 3 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 5 6 (by decide))
  have h31 : 12 * (R.A + 0 + 0 + 0 + R.B 4 + 0 + 0 - 0 - 0 - 0 - R.C 4 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 4 6 (by decide))
  have h32 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - R.C 0 4 5 - R.C 0 4 5 - 0 - R.C 4 5 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 5 5 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h10) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h10 + 2 * h11) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h10) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h10) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h10) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h10) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h6 - 3 * h10) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h10 + 2 * h27) / 4
  have x8 : R.B 7 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h10 + 2 * h16) / 4
  have x9 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h10 - h11
  have x10 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h10
  have x11 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h9 - h11
  have x12 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h11 + h12
  have x13 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h11 + h13
  have x14 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h11 + h14
  have x15 : R.C 0 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h10 + h15
  have x16 : R.C 0 7 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 7 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h8 - h16
  have x17 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h10 + h17
  have x18 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h10 + h18
  have x19 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h10 + h19
  have x20 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h10 + h20
  have x21 : R.C 1 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h10 + h21
  have x22 : R.C 1 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h10 + h22
  have x23 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h10 + h23
  have x24 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h9 - 3 * h10 + h11 + h24
  have x25 : R.C 2 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h10 - h18 + h25
  have x26 : R.C 2 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 2 * h0 + h2 - 2 * h10 - h21 + h26
  have x27 : R.C 2 6 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 6 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h7 - h27
  have x28 : R.C 3 3 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h28
  have x29 : R.C 3 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h10 + h29
  have x30 : R.C 3 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h10 + h11 - h14 + h30
  have x31 : R.C 4 4 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h31
  have x32 : R.C 4 5 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 5 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 + h11 - h13 + h32
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 8 × Fin 8 × Fin 8) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 7), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 7), (1, 6, 7), (2, 2, 5), (2, 3, 6), (2, 4, 7), (2, 5, 7), (2, 6, 6), (3, 3, 7), (3, 4, 7), (3, 5, 6), (4, 4, 6), (4, 5, 5)]
    have cover : ∀ a b c : Fin 8, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 19. The 40 equations use the pivot rows of the audited minor.
private theorem boundary_9 (R : QuarticReduction 9) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 6 (by decide))
  have h8 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - R.C 2 7 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 7 7 (by decide))
  have h9 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - R.C 0 8 8 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 8 8 (by decide))
  have h10 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h11 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 7 (by decide))
  have h12 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h13 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h14 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h15 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 0 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 5 6 (by decide))
  have h16 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - R.C 0 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 6 7 (by decide))
  have h17 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 7 8 (by decide))
  have h18 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 8 8 (by decide))
  have h19 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h20 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h21 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h22 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 6 (by decide))
  have h23 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 7 (by decide))
  have h24 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 6 8 - R.C 1 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 6 8 (by decide))
  have h25 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 7 8 - R.C 1 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 7 8 (by decide))
  have h26 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h27 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 2 3 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 6 (by decide))
  have h28 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 7 (by decide))
  have h29 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 5 8 (by decide))
  have h30 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 6 8 - R.C 2 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 6 8 (by decide))
  have h31 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 7 7 (by decide))
  have h32 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 7 (by decide))
  have h33 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 4 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 4 8 (by decide))
  have h34 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 3 5 - 0 - 0 - R.C 3 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 5 8 (by decide))
  have h35 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - R.C 3 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 6 7 (by decide))
  have h36 : 12 * (R.A + 0 + 0 + 0 + R.B 4 + 0 + 0 - 0 - 0 - 0 - R.C 4 4 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 4 8 (by decide))
  have h37 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 4 5 - 0 - 0 - R.C 4 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 5 7 (by decide))
  have h38 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - R.C 4 6 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 6 6 (by decide))
  have h39 : 12 * (R.A + 0 + 0 + 0 + R.B 5 + 0 + 0 - 0 - R.C 0 5 6 - R.C 0 5 6 - R.C 5 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 5 6 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h11) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h11 + 2 * h12) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h11) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h11) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h11) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h11) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h6 - 3 * h11) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h7 - 3 * h11) / 4
  have x8 : R.B 7 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h11 + 2 * h31) / 4
  have x9 : R.B 8 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h11 + 2 * h18) / 4
  have x10 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h11 - h12
  have x11 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h11
  have x12 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h10 - h12
  have x13 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h12 + h13
  have x14 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h12 + h14
  have x15 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h12 + h15
  have x16 : R.C 0 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h12 + h16
  have x17 : R.C 0 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h17
  have x18 : R.C 0 8 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 8 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h9 - h18
  have x19 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h11 + h19
  have x20 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h11 + h20
  have x21 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h21
  have x22 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h22
  have x23 : R.C 1 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h23
  have x24 : R.C 1 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h11 + h24
  have x25 : R.C 1 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h11 + h25
  have x26 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h11 + h26
  have x27 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h10 - 3 * h11 + h12 + h27
  have x28 : R.C 2 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h28
  have x29 : R.C 2 5 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h29
  have x30 : R.C 2 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 2 * h0 + h2 - 2 * h11 - h24 + h30
  have x31 : R.C 2 7 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 7 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h8 - h31
  have x32 : R.C 3 3 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h32
  have x33 : R.C 3 4 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h33
  have x34 : R.C 3 5 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h21 + h34
  have x35 : R.C 3 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h12 - h16 + h35
  have x36 : R.C 4 4 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 4 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h36
  have x37 : R.C 4 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h11 + h12 - h14 + h37
  have x38 : R.C 4 6 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 6 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h7 + h38
  have x39 : R.C 5 5 6 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 5 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 + h12 - h15 + h39
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 9 × Fin 9 × Fin 9) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 8), (0, 8, 8), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 7), (1, 6, 8), (1, 7, 8), (2, 2, 5), (2, 3, 6), (2, 4, 7), (2, 5, 8), (2, 6, 8), (2, 7, 7), (3, 3, 7), (3, 4, 8), (3, 5, 8), (3, 6, 7), (4, 4, 8), (4, 5, 7), (4, 6, 6), (5, 5, 6)]
    have cover : ∀ a b c : Fin 9, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 21. The 48 equations use the pivot rows of the audited minor.
private theorem boundary_10 (R : QuarticReduction 10) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 6 (by decide))
  have h8 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 7 7 (by decide))
  have h9 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - R.C 2 8 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 8 8 (by decide))
  have h10 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - R.C 0 9 9 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 9 9 (by decide))
  have h11 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h12 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 7 (by decide))
  have h13 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h14 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h15 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h16 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 0 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 5 6 (by decide))
  have h17 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - R.C 0 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 6 7 (by decide))
  have h18 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - R.C 0 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 7 8 (by decide))
  have h19 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 8 9 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 8 9 (by decide))
  have h20 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 9 9 (by decide))
  have h21 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h22 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h23 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h24 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 6 (by decide))
  have h25 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 7 (by decide))
  have h26 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 8 (by decide))
  have h27 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 7 9 - R.C 1 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 7 9 (by decide))
  have h28 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 8 9 - R.C 1 8 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 8 9 (by decide))
  have h29 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h30 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 2 3 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 6 (by decide))
  have h31 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 7 (by decide))
  have h32 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 5 8 (by decide))
  have h33 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 6 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 6 9 (by decide))
  have h34 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 7 9 - R.C 2 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 7 9 (by decide))
  have h35 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 8 8 (by decide))
  have h36 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 7 (by decide))
  have h37 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 3 4 - 0 - 0 - R.C 3 4 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 8 (by decide))
  have h38 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 3 5 - 0 - 0 - R.C 3 5 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 5 9 (by decide))
  have h39 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 6 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 6 9 (by decide))
  have h40 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - R.C 3 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 7 8 (by decide))
  have h41 : 12 * (R.A + 0 + 0 + 0 + R.B 4 + 0 + 0 - 0 - 0 - 0 - R.C 4 4 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 4 9 (by decide))
  have h42 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 5 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 5 9 (by decide))
  have h43 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 6 8 (by decide))
  have h44 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - R.C 4 7 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 7 7 (by decide))
  have h45 : 12 * (R.A + 0 + 0 + 0 + R.B 5 + 0 + 0 - 0 - 0 - 0 - R.C 5 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 5 8 (by decide))
  have h46 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 5 6 - 0 - R.C 0 6 7 - R.C 5 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 6 7 (by decide))
  have h47 : 4 * (R.A + 0 + 0 + 0 + R.B 6 + R.B 6 + R.B 6 - 0 - 0 - 0 - R.C 6 6 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 6 6 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h12) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h12 + 2 * h13) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h12) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h12) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h12) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h12) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h6 - 3 * h12) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h7 - 3 * h12) / 4
  have x8 : R.B 7 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h8 - 3 * h12) / 4
  have x9 : R.B 8 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h12 + 2 * h35) / 4
  have x10 : R.B 9 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h12 + 2 * h20) / 4
  have x11 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h12 - h13
  have x12 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h12
  have x13 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h11 - h13
  have x14 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h14
  have x15 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h15
  have x16 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h16
  have x17 : R.C 0 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h17
  have x18 : R.C 0 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h13 + h18
  have x19 : R.C 0 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h19
  have x20 : R.C 0 9 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 9 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h10 - h20
  have x21 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h12 + h21
  have x22 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h12 + h22
  have x23 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h23
  have x24 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h24
  have x25 : R.C 1 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h25
  have x26 : R.C 1 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h26
  have x27 : R.C 1 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h12 + h27
  have x28 : R.C 1 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h12 + h28
  have x29 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h12 + h29
  have x30 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h11 - 3 * h12 + h13 + h30
  have x31 : R.C 2 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h31
  have x32 : R.C 2 5 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h32
  have x33 : R.C 2 6 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 6 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h33
  have x34 : R.C 2 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 2 * h0 + h2 - 2 * h12 - h27 + h34
  have x35 : R.C 2 8 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 8 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h9 - h35
  have x36 : R.C 3 3 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h36
  have x37 : R.C 3 4 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h13 - h14 + h37
  have x38 : R.C 3 5 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 5 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h23 + h38
  have x39 : R.C 3 6 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 6 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h39
  have x40 : R.C 3 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h13 - h18 + h40
  have x41 : R.C 4 4 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 4 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h41
  have x42 : R.C 4 5 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 5 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h42
  have x43 : R.C 4 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + h43
  have x44 : R.C 4 7 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 7 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h8 + h44
  have x45 : R.C 5 5 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 5 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 + h45
  have x46 : R.C 5 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h12 + 2 * h13 - h16 - h17 + h46
  have x47 : R.C 6 6 6 = 0 := by
    apply fun h : (-4 : ℂ) * (R.C 6 6 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h0 - h7 + h12 + h47
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 10 × Fin 10 × Fin 10) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 8), (0, 8, 9), (0, 9, 9), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 7), (1, 6, 8), (1, 7, 9), (1, 8, 9), (2, 2, 5), (2, 3, 6), (2, 4, 7), (2, 5, 8), (2, 6, 9), (2, 7, 9), (2, 8, 8), (3, 3, 7), (3, 4, 8), (3, 5, 9), (3, 6, 9), (3, 7, 8), (4, 4, 9), (4, 5, 9), (4, 6, 8), (4, 7, 7), (5, 5, 8), (5, 6, 7), (6, 6, 6)]
    have cover : ∀ a b c : Fin 10, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 23. The 56 equations use the pivot rows of the audited minor.
private theorem boundary_11 (R : QuarticReduction 11) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 6 (by decide))
  have h8 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 7 7 (by decide))
  have h9 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 8 8 (by decide))
  have h10 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - 0 - R.C 2 9 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 9 9 (by decide))
  have h11 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 10 - 0 - 0 - R.C 0 10 10 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 10 10 (by decide))
  have h12 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h13 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 7 (by decide))
  have h14 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h15 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h16 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h17 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 0 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 5 6 (by decide))
  have h18 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - R.C 0 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 6 7 (by decide))
  have h19 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - R.C 0 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 7 8 (by decide))
  have h20 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 8 9 - R.C 0 8 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 8 9 (by decide))
  have h21 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 9 10 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 9 10 (by decide))
  have h22 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 10 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 10 10 (by decide))
  have h23 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h24 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h25 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h26 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 6 (by decide))
  have h27 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 7 (by decide))
  have h28 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 8 (by decide))
  have h29 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 7 9 (by decide))
  have h30 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 8 10 - R.C 1 8 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 8 10 (by decide))
  have h31 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 9 10 - R.C 1 9 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 9 10 (by decide))
  have h32 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h33 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 2 3 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 6 (by decide))
  have h34 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 7 (by decide))
  have h35 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 5 8 (by decide))
  have h36 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 6 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 6 9 (by decide))
  have h37 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 7 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 7 10 (by decide))
  have h38 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 8 10 - R.C 2 8 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 8 10 (by decide))
  have h39 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 9 9 (by decide))
  have h40 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 7 (by decide))
  have h41 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 3 4 - 0 - 0 - R.C 3 4 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 8 (by decide))
  have h42 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 5 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 5 9 (by decide))
  have h43 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 6 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 6 10 (by decide))
  have h44 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 7 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 7 10 (by decide))
  have h45 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 8 9 - R.C 3 8 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 8 9 (by decide))
  have h46 : 12 * (R.A + 0 + 0 + 0 + R.B 4 + 0 + 0 - 0 - 0 - 0 - R.C 4 4 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 4 9 (by decide))
  have h47 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 5 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 5 10 (by decide))
  have h48 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 4 6 - 0 - 0 - R.C 4 6 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 6 10 (by decide))
  have h49 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 7 9 (by decide))
  have h50 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - R.C 4 8 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 8 8 (by decide))
  have h51 : 12 * (R.A + 0 + 0 + 0 + R.B 5 + 0 + 0 - 0 - 0 - 0 - R.C 5 5 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 5 5 10 (by decide))
  have h52 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 5 6 - 0 - 0 - R.C 5 6 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 6 9 (by decide))
  have h53 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - R.C 5 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 7 8 (by decide))
  have h54 : 12 * (R.A + 0 + 0 + 0 + R.B 6 + 0 + 0 - 0 - 0 - 0 - R.C 6 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 6 8 (by decide))
  have h55 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - R.C 0 6 7 - R.C 0 6 7 - 0 - R.C 6 7 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 7 7 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h13) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h13 + 2 * h14) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h13) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h13) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h13) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h13) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h6 - 3 * h13) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h7 - 3 * h13) / 4
  have x8 : R.B 7 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h8 - 3 * h13) / 4
  have x9 : R.B 8 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h9 - 3 * h13) / 4
  have x10 : R.B 9 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h13 + 2 * h39) / 4
  have x11 : R.B 10 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h13 + 2 * h22) / 4
  have x12 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h13 - h14
  have x13 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h13
  have x14 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h12 - h14
  have x15 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h15
  have x16 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h16
  have x17 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h17
  have x18 : R.C 0 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h18
  have x19 : R.C 0 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h19
  have x20 : R.C 0 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h14 + h20
  have x21 : R.C 0 9 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 9 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h21
  have x22 : R.C 0 10 10 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 10 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h11 - h22
  have x23 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h13 + h23
  have x24 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h13 + h24
  have x25 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h25
  have x26 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h26
  have x27 : R.C 1 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h27
  have x28 : R.C 1 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h28
  have x29 : R.C 1 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h29
  have x30 : R.C 1 8 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 8 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h13 + h30
  have x31 : R.C 1 9 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 9 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h13 + h31
  have x32 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h13 + h32
  have x33 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h12 - 3 * h13 + h14 + h33
  have x34 : R.C 2 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h34
  have x35 : R.C 2 5 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h35
  have x36 : R.C 2 6 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 6 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h36
  have x37 : R.C 2 7 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 7 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h37
  have x38 : R.C 2 8 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 8 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 2 * h0 + h2 - 2 * h13 - h30 + h38
  have x39 : R.C 2 9 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 9 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h10 - h39
  have x40 : R.C 3 3 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h40
  have x41 : R.C 3 4 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h14 - h15 + h41
  have x42 : R.C 3 5 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 5 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h42
  have x43 : R.C 3 6 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 6 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h43
  have x44 : R.C 3 7 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 7 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h44
  have x45 : R.C 3 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h14 - h20 + h45
  have x46 : R.C 4 4 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 4 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h46
  have x47 : R.C 4 5 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 5 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h47
  have x48 : R.C 4 6 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 6 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h26 + h48
  have x49 : R.C 4 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h49
  have x50 : R.C 4 8 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 8 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h9 + h50
  have x51 : R.C 5 5 10 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 5 5 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 + h51
  have x52 : R.C 5 6 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 6 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h14 - h17 + h52
  have x53 : R.C 5 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h13 + h14 - h19 + h53
  have x54 : R.C 6 6 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 6 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h7 + h54
  have x55 : R.C 6 7 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 6 7 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h8 + h14 - h18 + h55
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 11 × Fin 11 × Fin 11) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 8), (0, 8, 9), (0, 9, 10), (0, 10, 10), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 7), (1, 6, 8), (1, 7, 9), (1, 8, 10), (1, 9, 10), (2, 2, 5), (2, 3, 6), (2, 4, 7), (2, 5, 8), (2, 6, 9), (2, 7, 10), (2, 8, 10), (2, 9, 9), (3, 3, 7), (3, 4, 8), (3, 5, 9), (3, 6, 10), (3, 7, 10), (3, 8, 9), (4, 4, 9), (4, 5, 10), (4, 6, 10), (4, 7, 9), (4, 8, 8), (5, 5, 10), (5, 6, 9), (5, 7, 8), (6, 6, 8), (6, 7, 7)]
    have cover : ∀ a b c : Fin 11, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

-- Odd length 25. The 65 equations use the pivot rows of the audited minor.
private theorem boundary_12 (R : QuarticReduction 12) : R.Vanishes := by
  have h0 : 4 * (R.A + R.B 0 + R.B 0 + 0 + R.B 0 + 0 + 0 - 0 - R.C 0 0 1 - R.C 0 0 1 - R.C 0 0 1) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 0 1 (by decide))
  have h1 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - R.C 0 1 2 - R.C 0 1 2) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 2 (by decide))
  have h2 : 4 * (R.A + 0 + 0 + 0 + R.B 1 + R.B 1 + R.B 1 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 1 (by decide))
  have h3 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 2 - R.C 0 1 2 - R.C 0 1 2 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 2 (by decide))
  have h4 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 3 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 3 (by decide))
  have h5 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 4 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 4 (by decide))
  have h6 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 5 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 5 (by decide))
  have h7 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 6 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 6 (by decide))
  have h8 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 7 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 7 7 (by decide))
  have h9 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 8 8 (by decide))
  have h10 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 9 9 (by decide))
  have h11 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 10 - 0 - 0 - 0 - R.C 2 10 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 10 10 (by decide))
  have h12 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 11 - 0 - 0 - R.C 0 11 11 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 11 11 (by decide))
  have h13 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 2 3 - R.C 0 2 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 3 (by decide))
  have h14 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 0 1 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 1 7 (by decide))
  have h15 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 2 5 (by decide))
  have h16 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 3 4 - R.C 0 3 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 3 4 (by decide))
  have h17 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 4 5 - R.C 0 4 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 4 5 (by decide))
  have h18 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 5 6 - R.C 0 5 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 5 6 (by decide))
  have h19 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 6 7 - R.C 0 6 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 6 7 (by decide))
  have h20 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 7 8 - R.C 0 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 7 8 (by decide))
  have h21 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 8 9 - R.C 0 8 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 8 9 (by decide))
  have h22 : 12 * (R.A + R.B 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 9 10 - R.C 0 9 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 0 9 10 (by decide))
  have h23 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 10 11 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 10 11 (by decide))
  have h24 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 11 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 11 11 (by decide))
  have h25 : 12 * (R.A + 0 + 0 + 0 + R.B 1 + 0 + 0 - 0 - 0 - 0 - R.C 1 1 3) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 1 3 (by decide))
  have h26 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 1 2 - 0 - 0 - R.C 1 2 4) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 2 4 (by decide))
  have h27 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 3 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 3 5 (by decide))
  have h28 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 4 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 4 6 (by decide))
  have h29 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 5 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 5 7 (by decide))
  have h30 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 6 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 6 8 (by decide))
  have h31 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 7 9 (by decide))
  have h32 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 1 8 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 1 8 10 (by decide))
  have h33 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 9 11 - R.C 1 9 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 9 11 (by decide))
  have h34 : 12 * (R.A + R.B 1 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 10 11 - R.C 1 10 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 1 10 11 (by decide))
  have h35 : 12 * (R.A + 0 + 0 + 0 + R.B 2 + 0 + 0 - 0 - 0 - 0 - R.C 2 2 5) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 2 5 (by decide))
  have h36 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 2 3 - 0 - 0 - R.C 2 3 6) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 3 6 (by decide))
  have h37 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 4 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 4 7 (by decide))
  have h38 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 5 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 5 8 (by decide))
  have h39 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 6 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 6 9 (by decide))
  have h40 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 7 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 2 7 10 (by decide))
  have h41 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 2 8 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 8 11 (by decide))
  have h42 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 1 9 11 - R.C 2 9 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 2 9 11 (by decide))
  have h43 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 10 - 0 - 0 - 0 - 0) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 10 10 (by decide))
  have h44 : 12 * (R.A + 0 + 0 + 0 + R.B 3 + 0 + 0 - 0 - 0 - 0 - R.C 3 3 7) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 3 7 (by decide))
  have h45 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 3 4 - 0 - 0 - R.C 3 4 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 4 8 (by decide))
  have h46 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 5 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 5 9 (by decide))
  have h47 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 6 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 6 10 (by decide))
  have h48 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 7 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 7 11 (by decide))
  have h49 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 3 8 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 3 8 11 (by decide))
  have h50 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 9 10 - R.C 3 9 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 3 9 10 (by decide))
  have h51 : 12 * (R.A + 0 + 0 + 0 + R.B 4 + 0 + 0 - 0 - 0 - 0 - R.C 4 4 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 4 9 (by decide))
  have h52 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 4 5 - 0 - 0 - R.C 4 5 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 5 10 (by decide))
  have h53 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 1 4 6 - 0 - 0 - R.C 4 6 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 6 11 (by decide))
  have h54 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 7 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 4 7 11 (by decide))
  have h55 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 4 8 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 8 10 (by decide))
  have h56 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 9 - 0 - 0 - 0 - R.C 4 9 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 4 9 9 (by decide))
  have h57 : 12 * (R.A + 0 + 0 + 0 + R.B 5 + 0 + 0 - 0 - 0 - 0 - R.C 5 5 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 5 5 11 (by decide))
  have h58 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 5 6 11) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 1 5 6 11 (by decide))
  have h59 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - 0 - R.C 5 7 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 7 10 (by decide))
  have h60 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - 0 - 0 - R.C 0 8 9 - R.C 5 8 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 5 8 9 (by decide))
  have h61 : 12 * (R.A + 0 + 0 + 0 + R.B 6 + 0 + 0 - 0 - 0 - 0 - R.C 6 6 10) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 6 10 (by decide))
  have h62 : 24 * (R.A + 0 + 0 + 0 + 0 + 0 + 0 - R.C 0 6 7 - 0 - 0 - R.C 6 7 9) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 7 9 (by decide))
  have h63 : 12 * (R.A + 0 + 0 + 0 + 0 + 0 + R.B 8 - 0 - 0 - 0 - R.C 6 8 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 6 8 8 (by decide))
  have h64 : 12 * (R.A + 0 + 0 + 0 + R.B 7 + 0 + 0 - 0 - R.C 0 7 8 - R.C 0 7 8 - R.C 7 7 8) = 0 :=
    mul_eq_zero_of_right _ (boundaryRow R 0 7 7 8 (by decide))
  have x0 : R.A = 0 := by
    linear_combination (-h0 + h14) / 8
  have x1 : R.B 0 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 0) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h14 + 2 * h15) / 4
  have x2 : R.B 1 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (h0 + 2 * h2 - h14) / 4
  have x3 : R.B 2 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 2 * h1 + 2 * h3 - h14) / 4
  have x4 : R.B 3 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h4 - 3 * h14) / 4
  have x5 : R.B 4 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h5 - 3 * h14) / 4
  have x6 : R.B 5 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h6 - 3 * h14) / 4
  have x7 : R.B 6 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h7 - 3 * h14) / 4
  have x8 : R.B 7 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h8 - 3 * h14) / 4
  have x9 : R.B 8 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h9 - 3 * h14) / 4
  have x10 : R.B 9 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 + 2 * h10 - 3 * h14) / 4
  have x11 : R.B 10 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h14 + 2 * h43) / 4
  have x12 : R.B 11 = 0 := by
    apply fun h : (6 : ℂ) * (R.B 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination (3 * h0 - 3 * h14 + 2 * h24) / 4
  have x13 : R.C 0 0 1 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 0 1) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h14 - h15
  have x14 : R.C 0 1 2 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 1 2) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h14
  have x15 : R.C 0 2 3 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 2 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h13 - h15
  have x16 : R.C 0 3 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 3 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h16
  have x17 : R.C 0 4 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 4 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h17
  have x18 : R.C 0 5 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 5 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h18
  have x19 : R.C 0 6 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 6 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h19
  have x20 : R.C 0 7 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h20
  have x21 : R.C 0 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h21
  have x22 : R.C 0 9 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 9 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h15 + h22
  have x23 : R.C 0 10 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 0 10 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h23
  have x24 : R.C 0 11 11 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 0 11 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h12 - h24
  have x25 : R.C 1 1 3 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 1 1 3) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h14 + h25
  have x26 : R.C 1 2 4 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 2 4) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h1 - 2 * h14 + h26
  have x27 : R.C 1 3 5 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 3 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h27
  have x28 : R.C 1 4 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 4 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h28
  have x29 : R.C 1 5 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 5 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h29
  have x30 : R.C 1 6 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 6 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h30
  have x31 : R.C 1 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h31
  have x32 : R.C 1 8 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 8 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h32
  have x33 : R.C 1 9 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 9 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h14 + h33
  have x34 : R.C 1 10 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 1 10 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h0 - h2 - h14 + h34
  have x35 : R.C 2 2 5 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 2 5) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h1 - h3 - h14 + h35
  have x36 : R.C 2 3 6 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 3 6) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - h13 - 3 * h14 + h15 + h36
  have x37 : R.C 2 4 7 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 4 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h37
  have x38 : R.C 2 5 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 5 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h38
  have x39 : R.C 2 6 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 6 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h39
  have x40 : R.C 2 7 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 7 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h40
  have x41 : R.C 2 8 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 8 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h41
  have x42 : R.C 2 9 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 2 9 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 2 * h0 + h2 - 2 * h14 - h33 + h42
  have x43 : R.C 2 10 10 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 2 10 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination h11 - h43
  have x44 : R.C 3 3 7 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 3 3 7) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h4 + h44
  have x45 : R.C 3 4 8 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 4 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h15 - h16 + h45
  have x46 : R.C 3 5 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 5 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h46
  have x47 : R.C 3 6 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 6 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h47
  have x48 : R.C 3 7 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 7 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h48
  have x49 : R.C 3 8 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 8 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h49
  have x50 : R.C 3 9 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 3 9 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h15 - h22 + h50
  have x51 : R.C 4 4 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 4 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h5 + h51
  have x52 : R.C 4 5 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 5 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h15 - h17 + h52
  have x53 : R.C 4 6 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 6 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h28 + h53
  have x54 : R.C 4 7 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 7 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h54
  have x55 : R.C 4 8 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 4 8 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h55
  have x56 : R.C 4 9 9 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 4 9 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h10 + h56
  have x57 : R.C 5 5 11 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 5 5 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h6 + h57
  have x58 : R.C 5 6 11 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 6 11) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h58
  have x59 : R.C 5 7 10 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 7 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h59
  have x60 : R.C 5 8 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 5 8 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h15 - h21 + h60
  have x61 : R.C 6 6 10 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 6 6 10) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h7 + h61
  have x62 : R.C 6 7 9 = 0 := by
    apply fun h : (-24 : ℂ) * (R.C 6 7 9) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination 3 * h0 - 3 * h14 + h15 - h19 + h62
  have x63 : R.C 6 8 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 6 8 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h9 + h63
  have x64 : R.C 7 7 8 = 0 := by
    apply fun h : (-12 : ℂ) * (R.C 7 7 8) = 0 => (mul_eq_zero.mp h).resolve_left (by norm_num)
    linear_combination -h8 + h15 - h20 + h64
  refine ⟨x0, fun i => ?_, boundary_symmetry R ?_⟩
  · fin_cases i <;> assumption
  · let ts : List (Fin 12 × Fin 12 × Fin 12) := [(0, 0, 1), (0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 5, 6), (0, 6, 7), (0, 7, 8), (0, 8, 9), (0, 9, 10), (0, 10, 11), (0, 11, 11), (1, 1, 3), (1, 2, 4), (1, 3, 5), (1, 4, 6), (1, 5, 7), (1, 6, 8), (1, 7, 9), (1, 8, 10), (1, 9, 11), (1, 10, 11), (2, 2, 5), (2, 3, 6), (2, 4, 7), (2, 5, 8), (2, 6, 9), (2, 7, 10), (2, 8, 11), (2, 9, 11), (2, 10, 10), (3, 3, 7), (3, 4, 8), (3, 5, 9), (3, 6, 10), (3, 7, 11), (3, 8, 11), (3, 9, 10), (4, 4, 9), (4, 5, 10), (4, 6, 11), (4, 7, 11), (4, 8, 10), (4, 9, 9), (5, 5, 11), (5, 6, 11), (5, 7, 10), (5, 8, 9), (6, 6, 10), (6, 7, 9), (6, 8, 8), (7, 7, 8)]
    have cover : ∀ a b c : Fin 12, a ≤ b → b ≤ c → triRes a b c → (a,b,c) ∈ ts := by
      decide
    have values : ∀ t ∈ ts, R.C t.1 t.2.1 t.2.2 = 0 := by
      simp only [ts, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
      exact ⟨x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64⟩
    intro a b c hab hbc
    by_cases hr : triRes a b c
    · exact values _ (cover a b c hab hbc hr)
    · exact R.c_zero a b c hr

theorem quartic_boundary_reduction {q : ℕ} (hlo : 5 ≤ q) (hhi : q ≤ 12)
    (R : QuarticReduction q) : R.Vanishes := by
  interval_cases q
  · exact boundary_5 R
  · exact boundary_6 R
  · exact boundary_7 R
  · exact boundary_8 R
  · exact boundary_9 R
  · exact boundary_10 R
  · exact boundary_11 R
  · exact boundary_12 R

/-- Nonresonant elimination recovers every quartic invariant for q ≥ 13. -/
theorem quartic_large_injective {q : ℕ} (hq : 13 ≤ q) :
    Function.Injective (invariantPush q 4) :=
  quartic_injective_of_reduction (quartic_large_reduction hq)

/-- The homogeneous quartic push is injective for every odd length from eleven on. -/
theorem quartic_injective {q : ℕ} (hq : 5 ≤ q) : Function.Injective (invariantPush q 4) := by
  by_cases h : 13 ≤ q
  · exact quartic_large_injective h
  · exact quartic_injective_of_reduction (quartic_boundary_reduction hq (by omega))

theorem cubic_mixture_fibers {q K K' : ℕ} (hq : 3 ≤ q)
    (X : Fin K → Signal q) (w : Fin K → ℝ) (Y : Fin K' → Signal q) (v : Fin K' → ℝ) :
    projectedMixture X w 3 = projectedMixture Y v 3 ↔ fullMixture X w 3 = fullMixture Y v 3 :=
  mixture_fibers_of_injective (cubic_injective hq) X w Y v

theorem quartic_mixture_fibers {q K K' : ℕ} (hq : 5 ≤ q)
    (X : Fin K → Signal q) (w : Fin K → ℝ) (Y : Fin K' → Signal q) (v : Fin K' → ℝ) :
    projectedMixture X w 4 = projectedMixture Y v 4 ↔ fullMixture X w 4 = fullMixture Y v 4 :=
  mixture_fibers_of_injective (quartic_injective hq) X w Y v

end
end Tier1C
