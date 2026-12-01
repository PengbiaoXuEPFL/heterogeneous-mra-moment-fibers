import Tier1C.PMRAOrder3And4
import Tier1.MinorRank

-- Check the finite certificates sequentially to bound memory on a local build.
set_option Elab.async false

namespace Tier1C
open scoped BigOperators Matrix

/-- Ordered tensor entries are constant on each of the listed unordered
dihedral orbits. Both directions of the coordinate identification are explicit. -/
structure OrbitChart (q n : ℕ) where
  index : (Fin 4 → Site q) → Fin n
  rep : Fin n → (Fin 4 → Site q)
  index_rep : ∀ i, index (rep i) = i
  lift_mem : ∀ v : Fin n → ℝ, (fun I => v (index I)) ∈ invariantSpace q 4
  recover : ∀ T : invariantSpace q 4, ∀ I, T.val I = T.val (rep (index I))

noncomputable def OrbitChart.lift {q n : ℕ} (D : OrbitChart q n) :
    (Fin n → ℝ) ≃ₗ[ℝ] invariantSpace q 4 where
  toFun v := ⟨fun I => v (D.index I), D.lift_mem v⟩
  invFun T i := T.val (D.rep i)
  left_inv v := funext fun i => congrArg v (D.index_rep i)
  right_inv T := Subtype.ext (funext fun I => (D.recover T I).symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OrbitChart.finrank {q n : ℕ} (D : OrbitChart q n) :
    Module.finrank ℝ (invariantSpace q 4) = n := by
  simpa using D.lift.symm.finrank_eq

/-- Each sign choice occurs once, in lexicographic order. -/
private def signMasks : List (Fin 4 → Bool) :=
  [![false,false,false,false], ![false,false,false,true],
   ![false,false,true,false], ![false,false,true,true],
   ![false,true,false,false], ![false,true,false,true],
   ![false,true,true,false], ![false,true,true,true],
   ![true,false,false,false], ![true,false,false,true],
   ![true,false,true,false], ![true,false,true,true],
   ![true,true,false,false], ![true,true,false,true],
   ![true,true,true,false], ![true,true,true,true]]

private theorem sum_signMasks {A : Type*} [AddCommMonoid A] (f : (Fin 4 → Bool) → A) :
    (signMasks.map f).sum = ∑ b, f b := by
  rw [← List.sum_toFinset f (show signMasks.Nodup by decide)]
  rw [show signMasks.toFinset = Finset.univ by decide]

/-- Evaluate the 16 ordered time-domain lifts directly in the coefficient ring. -/
def foldOrbitEval {q n : ℕ} {A : Type*} [AddCommMonoid A]
    (idx : (Fin 4 → Site q) → Fin n) (v : Fin n → A) (J : Fin 4 → Fin q) : A :=
  (signMasks.map (fun b => v (idx (fun j => signedSite (J j) (b j))))).sum

theorem push_lift_rat {q n : ℕ} (D : OrbitChart q n) (v : Fin n → ℚ) (J : Fin 4 → Fin q) :
    invariantPush q 4 (D.lift (fun i => (v i : ℝ))) J = ((foldOrbitEval D.index v J : ℚ) : ℝ) := by
  unfold foldOrbitEval
  rw [sum_signMasks, Rat.cast_sum]
  rfl


noncomputable section

private def chartKey {q : ℕ} (a b c : Site q) : ℕ :=
  (a.val * (2*q+1) + b.val) * (2*q+1) + c.val

/-- Read the six-bit orbit label or permutation witness at a normalized time tuple. -/
private def chartPacked (table k : ℕ) : ℕ := (table >>> (6*k)) % 64

private def chartIndexTable {q n : ℕ} [NeZero n] (table : ℕ)
    (I : Fin 4 → Site q) : Fin n :=
  Fin.ofNat n (chartPacked table (chartKey (I 1 - I 0) (I 2 - I 0) (I 3 - I 0)))

private def chartPerm (m : Fin 24) : Fin 4 → Fin 4 :=
  #[![0,1,2,3], ![0,1,3,2], ![0,2,1,3], ![0,2,3,1], ![0,3,1,2], ![0,3,2,1], ![1,0,2,3], ![1,0,3,2], ![1,2,0,3], ![1,2,3,0], ![1,3,0,2], ![1,3,2,0], ![2,0,1,3], ![2,0,3,1], ![2,1,0,3], ![2,1,3,0], ![2,3,0,1], ![2,3,1,0], ![3,0,1,2], ![3,0,2,1], ![3,1,0,2], ![3,1,2,0], ![3,2,0,1], ![3,2,1,0]][m.val]!

private def lab5 : ℕ := 0x1185103184249105248245109244183105181184249104085207245149209209145107205085248245245149208142107249106105207102109244189209145249106104146043185103043105181107205085207102185103041082040

def chartIndex5 : (Fin 4 → Site 2) → Fin 10 := chartIndexTable lab5

private def rep5 (i : Fin 10) : Fin 4 → Site 2 :=
  #[![0,0,0,0], ![0,0,0,1], ![0,0,0,2], ![0,0,1,1], ![0,0,1,2], ![0,0,1,3], ![0,0,1,4], ![0,0,2,2], ![0,0,2,3], ![0,1,2,3]][i.val]!

private def witness5 : ℕ := 0x246186076ac0531da0e13876913211c51451498261572e49256071e7b0a1d568884a24514826025b50b2ed9861999259465849e128910420880d41b18f8026c6480b5b1996599461041042010410430c10420c3000082000000081040000

private def lab7 : ℕ := 0x12481c614424541145014840b4934461d148f4911c645348b4081504514052441461c824124541145014508834c2ca4081914d22d13513134cc44c4d33113502d24d118814a2cc34808840b4934464081914d22cb1831cc3ce4911c74523d34cc44d44c4523d24471c62ce3cc1c31d148f4911d13513134cc4911c74523cf3070c62ce4934462102d14d22d02061cc3ce2c60c645348b40844c4d33113534cc44d44c4934462102cb30d20214a41145014914834c2ca1421504514052502d24d11884523d24471d14d22d02064114501491451872090442481c61440441461c824114a2cc3480862ce3cc1c31cc3ce2c60c834c2ca1422481c61440410830c2040

def chartIndex7 : (Fin 4 → Site 3) → Fin 20 := chartIndexTable lab7

private def rep7 (i : Fin 20) : Fin 4 → Site 3 :=
  #[![0,0,0,0], ![0,0,0,1], ![0,0,0,2], ![0,0,0,3], ![0,0,1,1], ![0,0,1,2], ![0,0,1,3], ![0,0,1,4], ![0,0,1,5], ![0,0,1,6], ![0,0,2,2], ![0,0,2,3], ![0,0,2,4], ![0,0,2,5], ![0,0,3,3], ![0,0,3,4], ![0,1,2,3], ![0,1,2,4], ![0,1,3,4], ![0,1,3,5]][i.val]!

private def witness7 : ℕ := 0x246186186076ac0417131da0ec0414c76830e138e1da78332138769144c3211c51451451498261456172e49256186071e7b2e7131c76acb2128769a7a38611d569122384a2451451482602661455cb2ed9aa6172e49249656071e89ec94a1c76a79e128a55568822128924514820980925b5142cb82699b18b2e4b66a46199924965946599ae7b0a2961049c884a24910420822088941b50b82089f6db18b82db5b18649dbed9861996599259465991049e128910410420880d35041b18f80d09f6c63cf80209b192000b426c649d000b5b1996596599461041041042010410410430c10410420c30c10420830c3000082083000000082000000000081041000000

private def lab9 : ℕ := 0x130b28920718530665a6db69918b64e71d79f68729a71482179b2096dd81881d6c921b7a181471a28769f79d70e64b19969b6da64630518720928b30130665a6db69918608b49140f38d64b1da7de75c39a49a3dd8a274f6d17dd56189e41b41e8a155d7d168f76289d3da49939c75e7da1cb18d38f41148b08b64e71d79f68764b1da7de75c38e1c329159551371a2886de86051d7d16d07a285579e59e79679e59f7558627906d169c52085e6c828739351559128329a71482179b21a49a3dd8a274f71a2886de8605143c810941561781d6c925b76062189e41b45f7557a285575f45b41b76062075b24920f5176154091096dd81881d6c96d17dd56189e41d7d16d07a285581d6c925b76061855024420f51782179b20a69c51d8a274f69268f6de86051c68a20941561750f20421b7a181471a29b41e8a155d7d179e59e79679e5a189e41b45f75582179b20a69c51455644a0c739371d79f6872d939a7de75c3992c72915955133870c769f79d70e64b68f76289d3da49f7558627906d17a285575f45b41d8a274f69268f71d79f6872d938e3d04522c218d65a6db69918c18b49140f38d18219969b6da64631939c75e7da1cb69c52085e6c829b76062075b2496de86051c68a21a7de75c3992c765a6db69918c1861c824a2cc04530b28920718504518720928b30118d38f41148b08739351559128320f51761540910941561750f2042915955133870cb49140f38d18230b2892071850410831040c2040

def chartIndex9 : (Fin 4 → Site 4) → Fin 35 := chartIndexTable lab9

private def rep9 (i : Fin 35) : Fin 4 → Site 4 :=
  #[![0,0,0,0], ![0,0,0,1], ![0,0,0,2], ![0,0,0,3], ![0,0,0,4], ![0,0,1,1], ![0,0,1,2], ![0,0,1,3], ![0,0,1,4], ![0,0,1,5], ![0,0,1,6], ![0,0,1,7], ![0,0,1,8], ![0,0,2,2], ![0,0,2,3], ![0,0,2,4], ![0,0,2,5], ![0,0,2,6], ![0,0,2,7], ![0,0,3,3], ![0,0,3,4], ![0,0,3,5], ![0,0,3,6], ![0,0,4,4], ![0,0,4,5], ![0,1,2,3], ![0,1,2,4], ![0,1,2,5], ![0,1,3,4], ![0,1,3,5], ![0,1,3,6], ![0,1,3,7], ![0,1,4,5], ![0,1,4,6], ![0,2,4,6]][i.val]!

private def witness9 : ℕ := 0x246186186186076ac04105c7131da0ec0410414c76830ec0413931da0c30e138e38769e0c332138e1da78330c32138769145130c3211c51451451451498261451586172e49256186186071e7b2e71c7131c76acb2e0534c71da7acb213931da69e0e386128769a7913238611d569145122384a2451451451482602661451455cb2ed9aa6186172e49249656186071e89ecba57131c76a7b2cb8a2871da6a7b2184a1c769a7888e184a5556912088e12892451451482098092661455172cb8269aa1575cb2e4b66aa96172e49249259656071e8a27b2594a1c71eb9e7b2128a5956a79e384a29555568820884a24924514820826024925b51450b2e08a699b5172cb82d9a6a8618b2e492d9a9a46199924925965946599a2b9ec94a296584ae79e128a5951049c822128924910420820882224941b5142e082225f6db18b2e082d99b6c618b2efb6d99b18649d92fb66a46199659924965946599659ae7b0a2961041049c884a24910410420822088941041b50b82088d41f6db18b8208827db6c648f82db5f6c6192480bedb5b18649d75dbed9861996596599259465996441049e128910410410420880d34d41041b18f80d34d09f6c63cf80d0827db18f3cf8020826c648f000b4209b192000000b426c649d740000b5b1996596596599461041041041042010410410410430c10410410420c30c10410420830c30c10420820c30c30000820820c3000000082083000000000082000000000000081041040000000

private def chartWord {q : ℕ} (a b c : Site q) : Fin 4 → Site q := ![0,a,b,c]
private def chartNorm {q : ℕ} (I : Fin 4 → Site q) : Fin 4 → Site q := fun j => I j - I 0

private theorem chartNorm_eq_word {q : ℕ} (I : Fin 4 → Site q) :
    chartNorm I = chartWord (I 1 - I 0) (I 2 - I 0) (I 3 - I 0) := by
  funext j
  fin_cases j <;> simp [chartNorm, chartWord]

private theorem chartPerm_injective : ∀ m : Fin 24, Function.Injective (chartPerm m) := by
  unfold Function.Injective
  decide +kernel

private def chartReindex {q : ℕ} (w : ℕ) (I : Fin 4 → Site q) : Fin 4 → Site q :=
  let p := chartPerm ⟨w / 2 % 24, by omega⟩
  chartNorm (if w % 2 = 1 then fun i => -(I (p i)) else I ∘ p)

private theorem chartTensor_norm {q : ℕ} (T : invariantSpace q 4) (I : Fin 4 → Site q) :
    T.val (chartNorm I) = T.val I := by
  change T.val (fun j => I j - I 0) = T.val I
  simpa only [sub_eq_add_neg] using T.property.2.1 I (-I 0)

private theorem chartTensor_reindex {q : ℕ} (T : invariantSpace q 4) (w : ℕ)
    (I : Fin 4 → Site q) : T.val (chartReindex w I) = T.val I := by
  let m : Fin 24 := ⟨w / 2 % 24, by omega⟩
  let π := Equiv.ofBijective (chartPerm m) (Finite.injective_iff_bijective.mp (chartPerm_injective m))
  have hp := T.property.1 I π
  unfold chartReindex
  rw [chartTensor_norm]
  split_ifs
  · exact (T.property.2.2 (I ∘ π)).trans hp
  · exact hp

private def makeOrbitChart {q n : ℕ} [NeZero n] (lab : ℕ)
    (rep : Fin n → Fin 4 → Site q) (wit : ℕ)
    (hr : ∀ i, chartIndexTable (n := n) lab (rep i) = i)
    (hn : ∀ a b c : Site q, chartIndexTable (n := n) lab (fun j => -chartWord a b c j) =
      chartIndexTable (n := n) lab (chartWord a b c))
    (hp : ∀ a b c : Site q, ∀ j : Fin 3, chartIndexTable (n := n) lab (chartWord a b c ∘ Equiv.swap j.castSucc j.succ) =
      chartIndexTable (n := n) lab (chartWord a b c))
    (hw : ∀ a b c : Site q, ∀ j, chartWord a b c j =
      chartReindex (chartPacked wit (chartKey a b c)) (rep (chartIndexTable (n := n) lab (chartWord a b c))) j) :
    OrbitChart q n where
  index := chartIndexTable (n := n) lab
  rep := rep
  index_rep := hr
  lift_mem := by
    intro v
    constructor
    · intro I π
      apply congrArg v
      let H : Submonoid (Equiv.Perm (Fin 4)) :=
        { carrier := {σ | ∀ J : Fin 4 → Site q, chartIndexTable (n := n) lab (J ∘ σ) = chartIndexTable (n := n) lab J}
          one_mem' := fun _ => rfl
          mul_mem' := fun {σ τ} hσ hτ J => (hτ (J ∘ σ)).trans (hσ J) }
      have hspan : Submonoid.closure (Set.range fun j : Fin 3 => Equiv.swap j.castSucc j.succ) ≤ H := by
        apply Submonoid.closure_le.mpr
        rintro _ ⟨j,rfl⟩ J
        have he := hp (J 1-J 0) (J 2-J 0) (J 3-J 0) j
        rw [← chartNorm_eq_word] at he
        simpa [chartNorm, chartIndexTable, Function.comp_def] using he
      rw [Equiv.Perm.mclosure_swap_castSucc_succ] at hspan
      exact (show π ∈ H from hspan (Submonoid.mem_top π)) I
    constructor
    · intro I s
      apply congrArg v
      simp [chartIndexTable]
    · intro I
      apply congrArg v
      have he := hn (I 1-I 0) (I 2-I 0) (I 3-I 0)
      rw [← chartNorm_eq_word] at he
      simpa [chartIndexTable, chartNorm, sub_eq_add_neg, add_comm] using he
  recover := by
    intro T I
    let a := I 1-I 0
    let b := I 2-I 0
    let c := I 3-I 0
    have he := funext (hw a b c)
    have hv := (congrArg T.val he).trans (chartTensor_reindex T _ _)
    change T.val I = T.val (rep (chartIndexTable (n := n) lab I))
    dsimp only [a,b,c] at hv
    rw [← chartNorm_eq_word] at hv
    simp only [chartTensor_norm] at hv
    simpa [chartIndexTable, chartNorm] using hv

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
def chart5 : OrbitChart 2 10 :=
  makeOrbitChart lab5 rep5 witness5 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
def chart7 : OrbitChart 3 20 :=
  makeOrbitChart lab7 rep7 witness7 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
def chart9 : OrbitChart 4 35 :=
  makeOrbitChart lab9 rep9 witness9 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-- Reading the free columns of a nullspace matrix recovers every coefficient
of a linear combination of its displayed rows. -/
private theorem independent_freeColumns {k n : ℕ} {F : Type*} [Field F]
    {v : Fin k → Fin n → F} (c : Fin k → Fin n)
    (hc : ∀ i j, v i (c j) = if i = j then 1 else 0) : LinearIndependent F v := by
  apply Fintype.linearIndependent_iff.mpr
  intro g hg j
  have hh := congrFun hg (c j)
  simpa [Finset.sum_apply, Pi.smul_apply, hc, smul_eq_mul, mul_ite] using hh

/-- A rational free-column witness remains independent in the real time-domain kernel. -/
theorem independent_lifted_kernel {q n k : ℕ} (D : OrbitChart q n)
    (v : Fin k → Fin n → ℚ) (c : Fin k → Fin n)
    (hc : ∀ i j, v i (c j) = if i = j then 1 else 0)
    (hz : ∀ i, D.lift (fun j => (v i j : ℝ)) ∈ LinearMap.ker (invariantPush q 4)) :
    LinearIndependent ℝ (fun i => (⟨D.lift (fun j => (v i j : ℝ)), hz i⟩ :
      LinearMap.ker (invariantPush q 4))) := by
  have hR : LinearIndependent ℝ (fun i j => (v i j : ℝ)) := by
    apply independent_freeColumns c
    intro i j
    rw [hc]
    split <;> norm_num
  have hl := hR.map' D.lift.toLinearMap D.lift.ker
  apply LinearIndependent.of_comp (LinearMap.ker (invariantPush q 4)).subtype
  exact hl

theorem kernel_finrank_lower_of_freeColumns {q n k : ℕ} (D : OrbitChart q n)
    (v : Fin k → Fin n → ℚ) (c : Fin k → Fin n)
    (hc : ∀ i j, v i (c j) = if i = j then 1 else 0)
    (hz : ∀ i, D.lift (fun j => (v i j : ℝ)) ∈ LinearMap.ker (invariantPush q 4)) :
    k ≤ Module.finrank ℝ (LinearMap.ker (invariantPush q 4)) := by
  simpa using (independent_lifted_kernel D v c hc hz).fintype_card_le_finrank

/-- Exact rational nullspace rows of the audited length-5 time-orbit matrix. -/
def auditBasis5 : Fin 5 → Fin 10 → ℚ :=
  ![![12, 0, -3, -4, 1, 1, 0, 0, 0, 0],
    ![-3, -3/4, 3/4, 2, -1, 0, 1, 0, 0, 0],
    ![0, 3/4, -3/4, -1, 0, 0, 0, 1, 0, 0],
    ![9, -3/4, -9/4, -2, 1, 0, 0, 0, 1, 0],
    ![3, 3/4, -3/4, -2, 0, 0, 0, 0, 0, 1]]

def auditFree5 : Fin 5 → Fin 10 := ![5, 6, 7, 8, 9]

theorem auditBasis5_free : ∀ i j, auditBasis5 i (auditFree5 j) = if i = j then 1 else 0 := by
  decide

theorem auditBasis5_independent : LinearIndependent ℚ auditBasis5 :=
  independent_freeColumns auditFree5 auditBasis5_free

/-- Exact rational nullspace rows of the audited length-7 time-orbit matrix. -/
def auditBasis7 : Fin 5 → Fin 20 → ℚ :=
  ![![6/5, -3/5, -3/5, -3/5, 2/5, -3/5, 1/5, -3/5, 1/5, 1, 2/5, 1/5, -3/5, 1, 2/5, 1, 0, 0, 0, 0],
    ![-3, 0, 3, 0, 1, 0, -1, 0, 0, -1, -3, 0, 1, -2, 1, 0, 1, 0, 0, 0],
    ![-42/5, 6/5, 6/5, 6/5, 6/5, -4/5, -2/5, -4/5, -2/5, 0, 6/5, -2/5, -4/5, 0, 6/5, 0, 0, 1, 0, 0],
    ![-9/5, 12/5, -3/5, -3/5, -13/5, 2/5, 1/5, -3/5, 1/5, -1, 7/5, -4/5, -3/5, 1, 7/5, 0, 0, 0, 1, 0],
    ![-3/5, -6/5, -6/5, 9/5, 9/5, -6/5, 2/5, -1/5, -3/5, 2, 9/5, 2/5, -6/5, 1, -11/5, 0, 0, 0, 0, 1]]

def auditFree7 : Fin 5 → Fin 20 := ![15, 16, 17, 18, 19]

theorem auditBasis7_free : ∀ i j, auditBasis7 i (auditFree7 j) = if i = j then 1 else 0 := by
  decide

theorem auditBasis7_independent : LinearIndependent ℚ auditBasis7 :=
  independent_freeColumns auditFree7 auditBasis7_free

/-- Exact rational nullspace rows of the audited length-9 time-orbit matrix. -/
def auditBasis9 : Fin 2 → Fin 35 → ℚ :=
  ![![-3, 0, 0, 3, 0, 1, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, -1, 0, 0, -3, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
    ![-12, 3, 3, 0, 3, 0, -1, -1, 0, -1, -1, 0, -1, 0, -1, -1, 0, -1, -1, 4, -1, -1, 8, 0, -1, 1, 1, 1, 0, 1, -3, 0, 1, 0, 1]]

def auditFree9 : Fin 2 → Fin 35 := ![33, 34]

theorem auditBasis9_free : ∀ i j, auditBasis9 i (auditFree9 j) = if i = j then 1 else 0 := by
  decide

theorem auditBasis9_independent : LinearIndependent ℚ auditBasis9 :=
  independent_freeColumns auditFree9 auditBasis9_free



private theorem fold_rat_of_scaled_int {q n : ℕ} (idx : (Fin 4 → Site q) → Fin n)
    (v : Fin n → ℚ) (z : Fin n → ℤ) (D : ℚ) (hD : D ≠ 0)
    (h : ∀ j, D * v j = (z j : ℚ)) (J : Fin 4 → Fin q)
    (hz : foldOrbitEval idx z J = 0) : foldOrbitEval idx v J = 0 := by
  apply (mul_eq_zero.mp ?_).resolve_left hD
  unfold foldOrbitEval at hz ⊢
  rw [sum_signMasks] at hz ⊢
  rw [Finset.mul_sum]
  simp_rw [h]
  exact_mod_cast hz
private def basis5Numerators : Fin 5 → Fin 10 → ℤ :=
  ![![48, 0, -12, -16, 4, 4, 0, 0, 0, 0],
    ![-12, -3, 3, 8, -4, 0, 4, 0, 0, 0],
    ![0, 3, -3, -4, 0, 0, 0, 4, 0, 0],
    ![36, -3, -9, -8, 4, 0, 0, 0, 4, 0],
    ![12, 3, -3, -8, 0, 0, 0, 0, 0, 4]]

private theorem basis5_scale : ∀ i j, (4 : ℚ) * auditBasis5 i j = (basis5Numerators i j : ℚ) := by
  set_option maxRecDepth 5000 in
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
/-- All 16 ordered output entries vanish under the genuine sixteen-term fold. -/
theorem auditBasis5_outputs (i : Fin 5) (J : Fin 4 → Fin 2) :
    foldOrbitEval chartIndex5 (auditBasis5 i) J = 0 := by
  apply fold_rat_of_scaled_int _ _ _ 4 (by norm_num) (basis5_scale i)
  have allRows : ∀ h : Fin 5, ∀ a b c d : Fin 2,
      foldOrbitEval chartIndex5 (basis5Numerators h) ![a,b,c,d] = 0 := by
    decide
  have hJ : J = ![J 0, J 1, J 2, J 3] := by funext j; fin_cases j <;> rfl
  rw [hJ]
  exact allRows i _ _ _ _

private def basis7Numerators : Fin 5 → Fin 20 → ℤ :=
  ![![6, -3, -3, -3, 2, -3, 1, -3, 1, 5, 2, 1, -3, 5, 2, 5, 0, 0, 0, 0],
    ![-15, 0, 15, 0, 5, 0, -5, 0, 0, -5, -15, 0, 5, -10, 5, 0, 5, 0, 0, 0],
    ![-42, 6, 6, 6, 6, -4, -2, -4, -2, 0, 6, -2, -4, 0, 6, 0, 0, 5, 0, 0],
    ![-9, 12, -3, -3, -13, 2, 1, -3, 1, -5, 7, -4, -3, 5, 7, 0, 0, 0, 5, 0],
    ![-3, -6, -6, 9, 9, -6, 2, -1, -3, 10, 9, 2, -6, 5, -11, 0, 0, 0, 0, 5]]

private theorem basis7_scale : ∀ i j, (5 : ℚ) * auditBasis7 i j = (basis7Numerators i j : ℚ) := by
  set_option maxRecDepth 5000 in
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
/-- All 81 ordered output entries vanish under the genuine sixteen-term fold. -/
theorem auditBasis7_outputs (i : Fin 5) (J : Fin 4 → Fin 3) :
    foldOrbitEval chartIndex7 (auditBasis7 i) J = 0 := by
  apply fold_rat_of_scaled_int _ _ _ 5 (by norm_num) (basis7_scale i)
  have allRows : ∀ h : Fin 5, ∀ a b c d : Fin 3,
      foldOrbitEval chartIndex7 (basis7Numerators h) ![a,b,c,d] = 0 := by
    decide
  have hJ : J = ![J 0, J 1, J 2, J 3] := by funext j; fin_cases j <;> rfl
  rw [hJ]
  exact allRows i _ _ _ _

private def basis9Numerators : Fin 2 → Fin 35 → ℤ :=
  ![![-3, 0, 0, 3, 0, 1, 0, 0, -1, 0, 0, -1, 0, 1, 0, 0, -1, 0, 0, -3, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0],
    ![-12, 3, 3, 0, 3, 0, -1, -1, 0, -1, -1, 0, -1, 0, -1, -1, 0, -1, -1, 4, -1, -1, 8, 0, -1, 1, 1, 1, 0, 1, -3, 0, 1, 0, 1]]

private theorem basis9_scale : ∀ i j, (1 : ℚ) * auditBasis9 i j = (basis9Numerators i j : ℚ) := by
  set_option maxRecDepth 5000 in
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
/-- All 256 ordered output entries vanish under the genuine sixteen-term fold. -/
theorem auditBasis9_outputs (i : Fin 2) (J : Fin 4 → Fin 4) :
    foldOrbitEval chartIndex9 (auditBasis9 i) J = 0 := by
  apply fold_rat_of_scaled_int _ _ _ 1 (by norm_num) (basis9_scale i)
  have allRows : ∀ h : Fin 2, ∀ a b c d : Fin 4,
      foldOrbitEval chartIndex9 (basis9Numerators h) ![a,b,c,d] = 0 := by
    decide
  have hJ : J = ![J 0, J 1, J 2, J 3] := by funext j; fin_cases j <;> rfl
  rw [hJ]
  exact allRows i _ _ _ _

private theorem lift_mem_ker_of_outputs {q n : ℕ} (D : OrbitChart q n) (v : Fin n → ℚ)
    (h : ∀ J, foldOrbitEval D.index v J = 0) :
    D.lift (fun j => (v j : ℝ)) ∈ LinearMap.ker (invariantPush q 4) := by
  apply funext
  intro J
  simp [push_lift_rat, h J]

theorem auditBasis5_lift_mem_ker (i : Fin 5) :
    chart5.lift (fun j => (auditBasis5 i j : ℝ)) ∈ LinearMap.ker (invariantPush 2 4) :=
  lift_mem_ker_of_outputs chart5 (auditBasis5 i) (auditBasis5_outputs i)

theorem auditBasis5_lift_independent : LinearIndependent ℝ
    (fun i => (⟨chart5.lift (fun j => (auditBasis5 i j : ℝ)), auditBasis5_lift_mem_ker i⟩ :
      LinearMap.ker (invariantPush 2 4))) :=
  independent_lifted_kernel chart5 auditBasis5 auditFree5 auditBasis5_free auditBasis5_lift_mem_ker

theorem quartic_kernel5_lower : 5 ≤ Module.finrank ℝ (LinearMap.ker (invariantPush 2 4)) :=
  kernel_finrank_lower_of_freeColumns chart5 auditBasis5 auditFree5 auditBasis5_free
    auditBasis5_lift_mem_ker

theorem auditBasis7_lift_mem_ker (i : Fin 5) :
    chart7.lift (fun j => (auditBasis7 i j : ℝ)) ∈ LinearMap.ker (invariantPush 3 4) :=
  lift_mem_ker_of_outputs chart7 (auditBasis7 i) (auditBasis7_outputs i)

theorem auditBasis7_lift_independent : LinearIndependent ℝ
    (fun i => (⟨chart7.lift (fun j => (auditBasis7 i j : ℝ)), auditBasis7_lift_mem_ker i⟩ :
      LinearMap.ker (invariantPush 3 4))) :=
  independent_lifted_kernel chart7 auditBasis7 auditFree7 auditBasis7_free auditBasis7_lift_mem_ker

theorem quartic_kernel7_lower : 5 ≤ Module.finrank ℝ (LinearMap.ker (invariantPush 3 4)) :=
  kernel_finrank_lower_of_freeColumns chart7 auditBasis7 auditFree7 auditBasis7_free
    auditBasis7_lift_mem_ker

theorem auditBasis9_lift_mem_ker (i : Fin 2) :
    chart9.lift (fun j => (auditBasis9 i j : ℝ)) ∈ LinearMap.ker (invariantPush 4 4) :=
  lift_mem_ker_of_outputs chart9 (auditBasis9 i) (auditBasis9_outputs i)

theorem auditBasis9_lift_independent : LinearIndependent ℝ
    (fun i => (⟨chart9.lift (fun j => (auditBasis9 i j : ℝ)), auditBasis9_lift_mem_ker i⟩ :
      LinearMap.ker (invariantPush 4 4))) :=
  independent_lifted_kernel chart9 auditBasis9 auditFree9 auditBasis9_free auditBasis9_lift_mem_ker

theorem quartic_kernel9_lower : 2 ≤ Module.finrank ℝ (LinearMap.ker (invariantPush 4 4)) :=
  kernel_finrank_lower_of_freeColumns chart9 auditBasis9 auditFree9 auditBasis9_free
    auditBasis9_lift_mem_ker

/-- Number of the sixteen ordered sign lifts lying in a specified time-domain orbit. -/
def orderedOrbitCount {q n : ℕ} (index : (Fin 4 → Site q) → Fin n)
    (row : Fin 4 → Fin q) (col : Fin n) : ℤ :=
  ∑ b : Fin 4 → Bool, if index (fun j => signedSite (row j) (b j)) = col then 1 else 0

/-- Selected images of orbit indicators remain independent if a square minor
of their ordered time-domain evaluations has a verified modular inverse. -/
theorem orbit_minor_rank {q n r : ℕ} (D : OrbitChart q n)
    (rows : Fin r → Fin 4 → Fin q) (cols : Fin r → Fin n)
    (A : Matrix (Fin r) (Fin r) ℤ) (B : Matrix (Fin r) (Fin r) (ZMod 101))
    (align : ∀ i j, orderedOrbitCount D.index (rows i) (cols j) = A i j)
    (cert : A.map (Int.cast : ℤ → ZMod 101) * B = 1) :
    r ≤ Module.finrank ℝ (LinearMap.range (invariantPush q 4)) := by
  let v (j : Fin r) : LinearMap.range (invariantPush q 4) :=
    (invariantPush q 4).rangeRestrict (D.lift (fun k => if k = cols j then 1 else 0))
  let readRows : LinearMap.range (invariantPush q 4) →ₗ[ℝ] (Fin r → ℝ) :=
    LinearMap.pi (fun i => (LinearMap.proj (rows i)).comp (LinearMap.range (invariantPush q 4)).subtype)
  have heq : readRows ∘ v = (A.map (Int.cast : ℤ → ℝ)).col := by
    funext j i
    change (∑ b : Fin 4 → Bool,
      if D.index (fun t => signedSite (rows i t) (b t)) = cols j then (1:ℝ) else 0) = (A i j : ℝ)
    rw [← align, orderedOrbitCount]
    push_cast
    rfl
  have hv : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp readRows
    rw [heq]
    exact Matrix.linearIndependent_cols_of_det_ne_zero (Tier1.real_det_ne_zero A B cert)
  simpa using hv.fintype_card_le_finrank

-- L = 5. Coordinates in the row selector are zero-based folded output indices.
private def rankRows5 : Fin 5 → Fin 4 → Fin 2 := ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![1, 1, 1, 1],
  ![0, 0, 1, 1],
  ![0, 1, 1, 1]]

private def rankCols5 : Fin 5 → Fin 10 := ![0, 1, 2, 3, 4]

private def rankMatrix5 : Matrix (Fin 5) (Fin 5) ℤ := ![
  ![2, 0, 8, 0, 0],
  ![0, 2, 2, 0, 0],
  ![2, 8, 0, 6, 0],
  ![0, 0, 0, 2, 4],
  ![0, 2, 2, 0, 6]]

private def rankInverse5 : Matrix (Fin 5) (Fin 5) (ZMod 101) := ![
  ![76, 49, 76, 75, 51],
  ![82, 38, 19, 44, 38],
  ![19, 13, 82, 57, 63],
  ![0, 34, 0, 51, 67],
  ![0, 84, 0, 0, 17]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rankInverse5_verified :
    rankMatrix5.map (Int.cast : ℤ → ZMod 101) * rankInverse5 = 1 := by
  apply Matrix.ext
  decide +kernel

private theorem rank5_of_counts (D : OrbitChart 2 10)
    (h : ∀ i j, orderedOrbitCount D.index (rankRows5 i) (rankCols5 j) = rankMatrix5 i j) :
    5 ≤ Module.finrank ℝ (LinearMap.range (invariantPush 2 4)) :=
  orbit_minor_rank D _ _ _ _ h rankInverse5_verified

-- L = 7. Coordinates in the row selector are zero-based folded output indices.
private def rankRows7 : Fin 15 → Fin 4 → Fin 3 := ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 2],
  ![1, 1, 1, 1],
  ![0, 0, 1, 1],
  ![0, 1, 2, 2],
  ![0, 2, 2, 2],
  ![0, 1, 1, 2],
  ![0, 1, 1, 1],
  ![0, 0, 1, 2],
  ![0, 0, 2, 2],
  ![1, 1, 1, 2],
  ![1, 1, 2, 2],
  ![1, 2, 2, 2],
  ![2, 2, 2, 2]]

private def rankCols7 : Fin 15 → Fin 20 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]

private def rankMatrix7 : Matrix (Fin 15) (Fin 15) ℤ := ![
  ![2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0],
  ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0],
  ![2, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6],
  ![0, 0, 0, 0, 2, 0, 4, 4, 0, 0, 0, 0, 0, 0, 2],
  ![0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0],
  ![0, 0, 2, 2, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 2, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 4, 0, 2],
  ![0, 2, 2, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0],
  ![0, 0, 0, 0, 2, 4, 0, 0, 4, 0, 2, 0, 0, 0, 0],
  ![0, 2, 2, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0],
  ![2, 8, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def rankInverse7 : Matrix (Fin 15) (Fin 15) (ZMod 101) := ![
  ![91, 30, 30, 81, 45, 11, 91, 11, 30, 71, 15, 91, 15, 30, 81],
  ![5, 10, 10, 10, 15, 71, 56, 45, 86, 15, 56, 30, 30, 86, 86],
  ![81, 36, 86, 10, 41, 45, 30, 45, 10, 41, 30, 30, 30, 86, 10],
  ![5, 10, 86, 86, 15, 45, 30, 71, 86, 15, 30, 56, 56, 10, 10],
  ![64, 44, 44, 27, 66, 70, 97, 71, 10, 91, 55, 98, 56, 10, 10],
  ![64, 86, 69, 69, 91, 96, 5, 20, 69, 66, 5, 47, 5, 27, 69],
  ![74, 30, 5, 64, 20, 86, 49, 86, 64, 20, 91, 49, 91, 5, 64],
  ![64, 27, 69, 69, 91, 96, 5, 96, 27, 91, 5, 5, 5, 69, 69],
  ![32, 22, 5, 5, 96, 86, 49, 10, 5, 96, 91, 57, 15, 64, 64],
  ![42, 67, 0, 59, 25, 0, 0, 51, 0, 50, 0, 34, 76, 0, 0],
  ![47, 43, 10, 27, 65, 71, 98, 71, 44, 90, 56, 98, 56, 10, 27],
  ![32, 22, 64, 64, 96, 10, 57, 86, 5, 96, 15, 49, 91, 5, 5],
  ![64, 86, 27, 69, 91, 20, 47, 96, 69, 66, 5, 5, 5, 69, 69],
  ![42, 67, 0, 0, 25, 51, 34, 0, 0, 50, 76, 0, 0, 0, 59],
  ![64, 44, 10, 10, 66, 71, 98, 70, 10, 91, 56, 97, 55, 44, 27]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rankInverse7_verified :
    rankMatrix7.map (Int.cast : ℤ → ZMod 101) * rankInverse7 = 1 := by
  apply Matrix.ext
  decide +kernel

private theorem rank7_of_counts (D : OrbitChart 3 20)
    (h : ∀ i j, orderedOrbitCount D.index (rankRows7 i) (rankCols7 j) = rankMatrix7 i j) :
    15 ≤ Module.finrank ℝ (LinearMap.range (invariantPush 3 4)) :=
  orbit_minor_rank D _ _ _ _ h rankInverse7_verified

-- L = 9. Coordinates in the row selector are zero-based folded output indices.
private def rankRows9 : Fin 33 → Fin 4 → Fin 4 := ![
  ![0, 0, 0, 0],
  ![0, 0, 0, 1],
  ![0, 0, 0, 2],
  ![0, 0, 0, 3],
  ![1, 1, 1, 1],
  ![0, 0, 1, 1],
  ![0, 1, 2, 2],
  ![0, 0, 1, 3],
  ![0, 1, 1, 1],
  ![0, 1, 1, 2],
  ![0, 1, 1, 3],
  ![0, 2, 2, 3],
  ![0, 2, 3, 3],
  ![0, 0, 2, 2],
  ![0, 1, 3, 3],
  ![0, 2, 2, 2],
  ![0, 0, 2, 3],
  ![0, 3, 3, 3],
  ![0, 0, 1, 2],
  ![0, 0, 3, 3],
  ![1, 1, 1, 2],
  ![1, 1, 1, 3],
  ![1, 1, 2, 2],
  ![1, 1, 2, 3],
  ![1, 1, 3, 3],
  ![0, 1, 2, 3],
  ![1, 2, 2, 2],
  ![1, 2, 3, 3],
  ![1, 2, 2, 3],
  ![2, 2, 2, 2],
  ![2, 2, 2, 3],
  ![2, 2, 3, 3],
  ![2, 3, 3, 3]]

private def rankCols9 : Fin 33 → Fin 35 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]

private def rankMatrix9 : Matrix (Fin 33) (Fin 33) ℤ := ![
  ![2, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![2, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0],
  ![0, 2, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0],
  ![0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 4, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0],
  ![0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0],
  ![0, 0, 0, 2, 2, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 4],
  ![0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 2, 4, 0, 2],
  ![0, 2, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, 2, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 0, 0],
  ![2, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 2, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0],
  ![0, 2, 2, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

private def rankInverse9 : Matrix (Fin 33) (Fin 33) (ZMod 101) := ![
  ![63, 37, 25, 25, 88, 62, 78, 0, 75, 13, 36, 78, 65, 39, 65, 90, 65, 51, 13, 13, 87, 10, 88, 46, 23, 0, 77, 49, 75, 1, 90, 52, 38],
  ![25, 25, 0, 37, 13, 13, 88, 75, 64, 0, 52, 88, 75, 0, 75, 63, 75, 12, 0, 62, 13, 14, 0, 39, 39, 0, 25, 13, 13, 63, 63, 88, 63],
  ![38, 38, 0, 38, 0, 0, 88, 0, 63, 88, 13, 88, 88, 88, 88, 25, 88, 63, 88, 0, 76, 51, 13, 39, 13, 0, 0, 13, 13, 63, 25, 88, 0],
  ![76, 26, 0, 89, 63, 13, 88, 26, 63, 0, 75, 88, 0, 0, 0, 63, 0, 38, 0, 13, 38, 88, 0, 13, 88, 0, 25, 13, 88, 63, 12, 88, 38],
  ![63, 25, 38, 25, 76, 0, 88, 88, 76, 0, 26, 88, 88, 88, 88, 88, 88, 63, 0, 88, 76, 64, 0, 26, 26, 0, 63, 0, 13, 63, 0, 0, 63],
  ![80, 38, 59, 59, 38, 13, 25, 0, 76, 63, 38, 25, 13, 88, 63, 88, 13, 84, 63, 63, 21, 13, 38, 0, 76, 0, 42, 0, 25, 84, 88, 0, 38],
  ![0, 59, 0, 80, 63, 63, 13, 76, 46, 0, 50, 38, 0, 76, 76, 55, 0, 38, 76, 38, 63, 29, 0, 88, 88, 0, 17, 63, 63, 38, 38, 38, 80],
  ![80, 80, 0, 97, 42, 0, 38, 76, 63, 38, 88, 38, 38, 38, 38, 59, 38, 38, 38, 76, 42, 8, 63, 88, 88, 0, 0, 63, 63, 80, 17, 38, 0],
  ![42, 25, 0, 4, 80, 63, 38, 25, 38, 0, 76, 38, 0, 0, 0, 80, 0, 80, 0, 63, 21, 38, 0, 63, 38, 0, 0, 63, 38, 80, 97, 38, 21],
  ![21, 84, 21, 42, 42, 25, 38, 63, 84, 0, 25, 13, 13, 38, 13, 97, 38, 97, 0, 38, 42, 46, 0, 50, 25, 0, 38, 25, 63, 38, 76, 76, 80],
  ![80, 59, 21, 59, 42, 0, 38, 38, 84, 0, 25, 38, 38, 38, 38, 38, 38, 38, 0, 38, 42, 46, 0, 25, 25, 0, 38, 0, 63, 80, 0, 0, 80],
  ![0, 0, 0, 80, 21, 63, 38, 0, 63, 0, 0, 38, 0, 0, 0, 80, 0, 80, 0, 38, 21, 63, 0, 63, 63, 0, 59, 63, 38, 80, 38, 38, 21],
  ![80, 21, 0, 97, 0, 0, 63, 0, 80, 38, 63, 38, 13, 63, 38, 84, 13, 38, 63, 76, 42, 84, 63, 88, 63, 0, 42, 63, 63, 21, 0, 38, 17],
  ![80, 38, 59, 42, 38, 13, 25, 0, 93, 13, 38, 25, 63, 38, 63, 4, 63, 0, 13, 63, 38, 97, 88, 0, 76, 0, 8, 0, 25, 84, 4, 0, 21],
  ![0, 0, 0, 80, 21, 63, 38, 0, 63, 0, 25, 38, 76, 0, 76, 80, 76, 38, 0, 38, 63, 4, 0, 88, 63, 0, 59, 63, 63, 80, 38, 38, 80],
  ![21, 63, 0, 21, 42, 25, 38, 0, 4, 63, 63, 38, 38, 38, 38, 17, 38, 80, 63, 0, 42, 84, 38, 63, 63, 0, 76, 63, 38, 38, 17, 38, 0],
  ![42, 25, 0, 63, 80, 63, 38, 25, 80, 0, 76, 38, 0, 0, 0, 21, 0, 21, 0, 63, 21, 97, 0, 63, 38, 0, 59, 63, 38, 80, 97, 38, 21],
  ![80, 59, 21, 17, 42, 0, 38, 38, 42, 0, 25, 38, 38, 38, 38, 97, 38, 80, 0, 38, 42, 88, 0, 25, 25, 0, 80, 0, 63, 80, 0, 0, 80],
  ![80, 17, 38, 59, 0, 76, 38, 38, 17, 76, 25, 38, 38, 38, 38, 80, 38, 80, 76, 38, 42, 46, 25, 50, 25, 0, 4, 0, 88, 21, 42, 0, 80],
  ![46, 54, 59, 75, 55, 63, 25, 100, 93, 63, 90, 25, 12, 88, 12, 88, 12, 67, 63, 12, 55, 14, 38, 1, 77, 0, 42, 0, 26, 0, 55, 0, 4],
  ![59, 59, 0, 55, 63, 63, 38, 76, 4, 0, 50, 38, 76, 0, 76, 80, 76, 38, 0, 13, 63, 29, 0, 88, 88, 0, 17, 63, 63, 80, 80, 38, 80],
  ![21, 21, 0, 63, 0, 0, 38, 0, 80, 38, 63, 38, 38, 38, 38, 17, 38, 80, 38, 0, 42, 42, 63, 88, 63, 0, 0, 63, 63, 80, 59, 38, 0],
  ![84, 67, 59, 12, 30, 13, 62, 75, 22, 0, 53, 62, 24, 75, 24, 79, 100, 96, 25, 62, 47, 57, 76, 91, 65, 50, 92, 64, 64, 88, 29, 12, 46],
  ![97, 89, 42, 93, 21, 13, 25, 51, 42, 63, 88, 25, 63, 38, 63, 21, 63, 0, 63, 13, 38, 46, 38, 51, 25, 0, 25, 51, 25, 84, 71, 50, 38],
  ![17, 34, 0, 72, 63, 38, 38, 51, 4, 0, 50, 63, 0, 0, 0, 21, 76, 80, 0, 13, 80, 29, 0, 63, 88, 0, 0, 38, 63, 21, 4, 63, 80],
  ![21, 4, 42, 42, 80, 63, 25, 25, 59, 63, 13, 0, 63, 63, 63, 21, 63, 42, 88, 63, 38, 55, 38, 51, 76, 0, 0, 76, 76, 0, 80, 0, 21],
  ![0, 80, 80, 21, 59, 38, 63, 0, 38, 0, 76, 25, 63, 63, 25, 4, 63, 63, 38, 63, 59, 34, 0, 76, 76, 0, 42, 38, 38, 42, 63, 63, 21],
  ![0, 80, 0, 42, 59, 38, 63, 63, 17, 0, 76, 63, 0, 63, 63, 63, 63, 42, 63, 63, 59, 55, 0, 13, 76, 0, 63, 38, 0, 42, 84, 63, 0],
  ![80, 17, 21, 80, 21, 38, 0, 38, 21, 0, 25, 0, 63, 38, 38, 17, 63, 0, 0, 0, 80, 84, 0, 38, 63, 0, 21, 38, 0, 0, 63, 63, 0],
  ![21, 42, 0, 84, 38, 38, 25, 25, 76, 0, 51, 63, 25, 63, 25, 84, 63, 63, 0, 25, 38, 72, 0, 51, 13, 0, 84, 38, 38, 42, 42, 63, 21],
  ![80, 59, 0, 17, 84, 63, 13, 76, 46, 0, 75, 13, 51, 76, 51, 55, 13, 55, 38, 13, 25, 75, 63, 100, 12, 76, 17, 88, 88, 38, 17, 76, 38],
  ![59, 97, 21, 97, 42, 0, 0, 13, 4, 63, 88, 0, 0, 0, 0, 80, 0, 0, 63, 38, 0, 4, 38, 38, 63, 0, 38, 38, 0, 0, 84, 63, 80],
  ![0, 80, 80, 80, 0, 0, 0, 38, 21, 38, 38, 25, 50, 0, 25, 21, 25, 84, 38, 63, 59, 38, 38, 13, 38, 0, 80, 38, 76, 0, 0, 63, 63]]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem rankInverse9_verified :
    rankMatrix9.map (Int.cast : ℤ → ZMod 101) * rankInverse9 = 1 := by
  apply Matrix.ext
  decide +kernel

private theorem rank9_of_counts (D : OrbitChart 4 35)
    (h : ∀ i j, orderedOrbitCount D.index (rankRows9 i) (rankCols9 j) = rankMatrix9 i j) :
    33 ≤ Module.finrank ℝ (LinearMap.range (invariantPush 4 4)) :=
  orbit_minor_rank D _ _ _ _ h rankInverse9_verified


-- Orbit labels of the sixteen signed lifts, in the same order as signMasks.
private def minorLifts5 (i : Fin 5) : List (Fin 10) :=
  #[[0, 2, 2, 7, 2, 7, 7, 2, 2, 7, 7, 2, 7, 2, 2, 0],
    [1, 2, 5, 8, 5, 8, 8, 5, 5, 8, 8, 5, 8, 5, 2, 1],
    [0, 1, 1, 3, 1, 3, 3, 1, 1, 3, 3, 1, 3, 1, 1, 0],
    [3, 4, 4, 7, 5, 9, 9, 5, 5, 9, 9, 5, 7, 4, 4, 3],
    [1, 6, 6, 4, 6, 4, 4, 2, 2, 4, 4, 6, 4, 6, 6, 1]][i.val]!

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem align5 : ∀ i j, orderedOrbitCount chartIndex5 (rankRows5 i) (rankCols5 j) = rankMatrix5 i j := by
  have lifts : ∀ i : Fin 5, signMasks.map (fun b => chartIndex5 (fun t => signedSite (rankRows5 i t) (b t))) =
      minorLifts5 i := by decide +kernel
  have counts : ∀ i j, ((minorLifts5 i).map (fun c => if c = rankCols5 j then (1 : ℤ) else 0)).sum =
      rankMatrix5 i j := by decide +kernel
  intro i j
  rw [← counts, ← lifts, List.map_map, orderedOrbitCount, ← sum_signMasks]
  rfl

-- Orbit labels of the sixteen signed lifts, in the same order as signMasks.
private def minorLifts7 (i : Fin 15) : List (Fin 20) :=
  #[[0, 2, 2, 10, 2, 10, 10, 2, 2, 10, 10, 2, 10, 2, 2, 0],
    [1, 3, 8, 11, 8, 11, 11, 8, 8, 11, 11, 8, 11, 8, 3, 1],
    [2, 3, 13, 12, 13, 12, 12, 13, 13, 12, 12, 13, 12, 13, 3, 2],
    [0, 3, 3, 14, 3, 14, 14, 3, 3, 14, 14, 3, 14, 3, 3, 0],
    [4, 7, 7, 14, 6, 18, 18, 6, 6, 18, 18, 6, 14, 7, 7, 4],
    [5, 16, 16, 11, 13, 17, 17, 7, 7, 17, 17, 13, 11, 16, 16, 5],
    [2, 8, 8, 6, 8, 6, 6, 3, 3, 6, 6, 8, 6, 8, 8, 2],
    [9, 8, 17, 18, 17, 18, 12, 7, 7, 12, 18, 17, 18, 17, 8, 9],
    [1, 7, 7, 15, 7, 15, 15, 3, 3, 15, 15, 7, 15, 7, 7, 1],
    [5, 6, 12, 15, 17, 19, 19, 17, 17, 19, 19, 17, 15, 12, 6, 5],
    [10, 11, 11, 14, 12, 19, 19, 12, 12, 19, 19, 12, 14, 11, 11, 10],
    [1, 2, 6, 11, 6, 11, 11, 6, 6, 11, 11, 6, 11, 6, 2, 1],
    [4, 5, 5, 10, 8, 16, 16, 8, 8, 16, 16, 8, 10, 5, 5, 4],
    [1, 9, 9, 5, 9, 5, 5, 2, 2, 5, 5, 9, 5, 9, 9, 1],
    [0, 1, 1, 4, 1, 4, 4, 1, 1, 4, 4, 1, 4, 1, 1, 0]][i.val]!

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem align7 : ∀ i j, orderedOrbitCount chartIndex7 (rankRows7 i) (rankCols7 j) = rankMatrix7 i j := by
  have lifts : ∀ i : Fin 15, signMasks.map (fun b => chartIndex7 (fun t => signedSite (rankRows7 i t) (b t))) =
      minorLifts7 i := by decide +kernel
  have counts : ∀ i j, ((minorLifts7 i).map (fun c => if c = rankCols7 j then (1 : ℤ) else 0)).sum =
      rankMatrix7 i j := by decide +kernel
  intro i j
  rw [← counts, ← lifts, List.map_map, orderedOrbitCount, ← sum_signMasks]
  rfl

-- Orbit labels of the sixteen signed lifts, in the same order as signMasks.
private def minorLifts9 (i : Fin 33) : List (Fin 35) :=
  #[[0, 2, 2, 13, 2, 13, 13, 2, 2, 13, 13, 2, 13, 2, 2, 0],
    [1, 3, 11, 14, 11, 14, 14, 11, 11, 14, 14, 11, 14, 11, 3, 1],
    [2, 4, 18, 15, 18, 15, 15, 18, 18, 15, 15, 18, 15, 18, 4, 2],
    [3, 4, 17, 16, 17, 16, 16, 17, 17, 16, 16, 17, 16, 17, 4, 3],
    [0, 4, 4, 23, 4, 23, 23, 4, 4, 23, 23, 4, 23, 4, 4, 0],
    [5, 10, 10, 19, 7, 28, 28, 7, 7, 28, 28, 7, 19, 10, 10, 5],
    [6, 27, 27, 24, 16, 33, 33, 8, 8, 33, 33, 16, 24, 27, 27, 6],
    [7, 8, 22, 21, 31, 30, 30, 31, 31, 30, 30, 31, 21, 22, 8, 7],
    [1, 8, 8, 20, 8, 20, 20, 3, 3, 20, 20, 8, 20, 8, 8, 1],
    [12, 9, 27, 32, 27, 32, 21, 10, 10, 21, 32, 27, 32, 27, 9, 12],
    [11, 10, 30, 33, 30, 33, 22, 17, 17, 22, 33, 30, 33, 30, 10, 11],
    [11, 18, 31, 29, 31, 29, 16, 9, 9, 16, 29, 31, 29, 31, 18, 11],
    [7, 26, 26, 15, 17, 27, 27, 9, 9, 27, 27, 17, 15, 26, 26, 7],
    [13, 16, 16, 23, 15, 34, 34, 15, 15, 34, 34, 15, 23, 16, 16, 13],
    [14, 28, 28, 20, 22, 30, 30, 16, 16, 30, 30, 22, 20, 28, 28, 14],
    [2, 17, 17, 21, 17, 21, 21, 4, 4, 21, 21, 17, 21, 17, 17, 2],
    [14, 15, 21, 24, 29, 34, 34, 29, 29, 34, 34, 29, 24, 21, 15, 14],
    [3, 10, 10, 8, 10, 8, 8, 4, 4, 8, 8, 10, 8, 10, 10, 3],
    [6, 9, 17, 20, 26, 29, 29, 26, 26, 29, 29, 26, 20, 17, 9, 6],
    [19, 20, 20, 23, 21, 33, 33, 21, 21, 33, 33, 21, 23, 20, 20, 19],
    [1, 4, 9, 24, 9, 24, 24, 9, 9, 24, 24, 9, 24, 9, 4, 1],
    [2, 3, 16, 21, 16, 21, 21, 16, 16, 21, 21, 16, 21, 16, 3, 2],
    [5, 8, 8, 23, 9, 32, 32, 9, 9, 32, 32, 9, 23, 8, 8, 5],
    [6, 7, 15, 20, 27, 29, 29, 27, 27, 29, 29, 27, 20, 15, 7, 6],
    [13, 14, 14, 19, 17, 31, 31, 17, 17, 31, 31, 17, 19, 14, 14, 13],
    [25, 26, 29, 32, 30, 34, 30, 27, 27, 30, 34, 30, 32, 29, 26, 25],
    [1, 10, 10, 20, 10, 20, 20, 4, 4, 20, 20, 10, 20, 10, 10, 1],
    [6, 25, 25, 14, 18, 26, 26, 10, 10, 26, 26, 18, 14, 25, 25, 6],
    [12, 11, 26, 28, 26, 28, 15, 8, 8, 15, 28, 26, 28, 26, 11, 12],
    [0, 3, 3, 19, 3, 19, 19, 3, 3, 19, 19, 3, 19, 3, 3, 0],
    [1, 2, 7, 14, 7, 14, 14, 7, 7, 14, 14, 7, 14, 7, 2, 1],
    [5, 6, 6, 13, 11, 25, 25, 11, 11, 25, 25, 11, 13, 6, 6, 5],
    [1, 12, 12, 6, 12, 6, 6, 2, 2, 6, 6, 12, 6, 12, 12, 1]][i.val]!

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem align9 : ∀ i j, orderedOrbitCount chartIndex9 (rankRows9 i) (rankCols9 j) = rankMatrix9 i j := by
  have lifts : ∀ i : Fin 33, signMasks.map (fun b => chartIndex9 (fun t => signedSite (rankRows9 i t) (b t))) =
      minorLifts9 i := by decide +kernel
  have counts : ∀ i j, ((minorLifts9 i).map (fun c => if c = rankCols9 j then (1 : ℤ) else 0)).sum =
      rankMatrix9 i j := by decide +kernel
  intro i j
  rw [← counts, ← lifts, List.map_map, orderedOrbitCount, ← sum_signMasks]
  rfl


/-- Rank and nullity of the ordered time-domain quartic fold at length 5. -/
theorem quartic_rank_nullity_5 :
    Module.finrank ℝ (LinearMap.range (invariantPush 2 4)) = 5 ∧
    Module.finrank ℝ (LinearMap.ker (invariantPush 2 4)) = 5 := by
  have hr := rank5_of_counts chart5 align5
  have hk := quartic_kernel5_lower
  have hdim := (invariantPush 2 4).finrank_range_add_finrank_ker
  rw [chart5.finrank] at hdim
  omega

theorem quartic_kernel_dim_5 : Module.finrank ℝ (LinearMap.ker (invariantPush 2 4)) = 5 :=
  quartic_rank_nullity_5.2

/-- The audited rational rows, lifted to real time tensors, form the entire kernel basis. -/
noncomputable def quarticKernelBasis5 : Module.Basis (Fin 5) ℝ (LinearMap.ker (invariantPush 2 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (K := ℝ) (V := LinearMap.ker (invariantPush 2 4))
    auditBasis5_lift_independent
    (by rw [Fintype.card_fin, quartic_kernel_dim_5])

theorem quarticKernelBasis5_apply (i : Fin 5) (I : Fin 4 → Site 2) :
    ((quarticKernelBasis5 i).val.val I) = (auditBasis5 i (chart5.index I) : ℝ) := by
  rw [quarticKernelBasis5, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Rank and nullity of the ordered time-domain quartic fold at length 7. -/
theorem quartic_rank_nullity_7 :
    Module.finrank ℝ (LinearMap.range (invariantPush 3 4)) = 15 ∧
    Module.finrank ℝ (LinearMap.ker (invariantPush 3 4)) = 5 := by
  have hr := rank7_of_counts chart7 align7
  have hk := quartic_kernel7_lower
  have hdim := (invariantPush 3 4).finrank_range_add_finrank_ker
  rw [chart7.finrank] at hdim
  omega

theorem quartic_kernel_dim_7 : Module.finrank ℝ (LinearMap.ker (invariantPush 3 4)) = 5 :=
  quartic_rank_nullity_7.2

/-- The audited rational rows, lifted to real time tensors, form the entire kernel basis. -/
noncomputable def quarticKernelBasis7 : Module.Basis (Fin 5) ℝ (LinearMap.ker (invariantPush 3 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (K := ℝ) (V := LinearMap.ker (invariantPush 3 4))
    auditBasis7_lift_independent
    (by rw [Fintype.card_fin, quartic_kernel_dim_7])

theorem quarticKernelBasis7_apply (i : Fin 5) (I : Fin 4 → Site 3) :
    ((quarticKernelBasis7 i).val.val I) = (auditBasis7 i (chart7.index I) : ℝ) := by
  rw [quarticKernelBasis7, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

/-- Rank and nullity of the ordered time-domain quartic fold at length 9. -/
theorem quartic_rank_nullity_9 :
    Module.finrank ℝ (LinearMap.range (invariantPush 4 4)) = 33 ∧
    Module.finrank ℝ (LinearMap.ker (invariantPush 4 4)) = 2 := by
  have hr := rank9_of_counts chart9 align9
  have hk := quartic_kernel9_lower
  have hdim := (invariantPush 4 4).finrank_range_add_finrank_ker
  rw [chart9.finrank] at hdim
  omega

theorem quartic_kernel_dim_9 : Module.finrank ℝ (LinearMap.ker (invariantPush 4 4)) = 2 :=
  quartic_rank_nullity_9.2

/-- The audited rational rows, lifted to real time tensors, form the entire kernel basis. -/
noncomputable def quarticKernelBasis9 : Module.Basis (Fin 2) ℝ (LinearMap.ker (invariantPush 4 4)) :=
  basisOfLinearIndependentOfCardEqFinrank (K := ℝ) (V := LinearMap.ker (invariantPush 4 4))
    auditBasis9_lift_independent
    (by rw [Fintype.card_fin, quartic_kernel_dim_9])

theorem quarticKernelBasis9_apply (i : Fin 2) (I : Fin 4 → Site 4) :
    ((quarticKernelBasis9 i).val.val I) = (auditBasis9 i (chart9.index I) : ℝ) := by
  rw [quarticKernelBasis9, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

private theorem noninjective_of_positive_nullity {q : ℕ}
    (h : 0 < Module.finrank ℝ (LinearMap.ker (invariantPush q 4))) :
    ¬ Function.Injective (invariantPush q 4) := by
  intro hi
  rw [LinearMap.ker_eq_bot.mpr hi, finrank_bot] at h
  omega

/-- At length three the all-equal orbit contributes twice at the only output;
the remaining entries contribute fourteen times. This also supplies a
nonzero input at length one, where there are no fourth-order outputs. -/
private def tinyEntry {q : ℕ} (I : Fin 4 → Site q) : ℤ :=
  if ∀ i j, I i = I j then 7 else -1

private noncomputable def tinyInvariant (q : ℕ) : invariantSpace q 4 :=
  ⟨fun I => (tinyEntry I : ℝ), by
    refine ⟨?_, ?_, ?_⟩
    · intro I σ
      have he : (∀ i j, I (σ i) = I (σ j)) ↔ (∀ i j, I i = I j) := by
        constructor
        · intro h i j
          simpa using h (σ.symm i) (σ.symm j)
        · exact fun h i j => h (σ i) (σ j)
      simp only [tinyEntry, Function.comp_apply, he]
    · intro I s
      simp only [tinyEntry, add_left_inj]
    · intro I
      simp only [tinyEntry, neg_inj]⟩

private theorem tinyInvariant_ne (q : ℕ) : tinyInvariant q ≠ 0 := by
  intro h
  have h0 := congrArg (fun x : invariantSpace q 4 => x.val (fun _ => (0 : Site q))) h
  change ((tinyEntry (fun _ : Fin 4 => (0 : Site q)) : ℤ) : ℝ) = 0 at h0
  norm_num [tinyEntry] at h0

theorem quartic_noninjective_length_one : ¬ Function.Injective (invariantPush 0 4) := by
  intro h
  apply tinyInvariant_ne 0
  apply (injective_iff_map_eq_zero _).mp h
  funext J
  exact Fin.elim0 (J 0)

theorem quartic_noninjective_length_three : ¬ Function.Injective (invariantPush 1 4) := by
  intro h
  apply tinyInvariant_ne 1
  apply (injective_iff_map_eq_zero _).mp h
  funext J
  have hJ : J = (fun _ => 0) := Subsingleton.elim _ _
  subst J
  change (∑ b : Fin 4 → Bool, ((tinyEntry (fun t => signedSite (0 : Fin 1) (b t)) : ℤ) : ℝ)) = 0
  exact_mod_cast (by decide : (∑ b : Fin 4 → Bool,
    tinyEntry (fun t => signedSite (0 : Fin 1) (b t))) = 0)

/-- Among all positive odd lengths, eleven is the first faithful quartic fold. -/
theorem quartic_injective_iff (q : ℕ) :
    Function.Injective (invariantPush q 4) ↔ 11 ≤ 2*q+1 := by
  constructor
  · intro hi
    by_contra! h
    have hq : q ≤ 4 := by omega
    interval_cases q
    · exact quartic_noninjective_length_one hi
    · exact quartic_noninjective_length_three hi
    · exact noninjective_of_positive_nullity (by rw [quartic_kernel_dim_5]; decide) hi
    · exact noninjective_of_positive_nullity (by rw [quartic_kernel_dim_7]; decide) hi
    · exact noninjective_of_positive_nullity (by rw [quartic_kernel_dim_9]; decide) hi
  · exact fun h => quartic_injective (by omega)

end
end Tier1C
