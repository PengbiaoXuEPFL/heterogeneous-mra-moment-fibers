import Tier1.HankelWitness
import Tier1.CertCase
import Tier1.MinorRank

/-! # The fifteen-dimensional slice with prescribed mixture weights -/

namespace Tier1

abbrev signalColumn (j : Fin 15) : Fin 17 := j.castLE (by decide)

def fixedInput {R : Type*} (x : Fin 15 → R) (a b : R) (j : Fin 17) : R :=
  if h : j.val < 15 then x ⟨j.val, h⟩ else if j.val = 15 then a else b

private def signalIndex (k : Fin 3) (i : Fin 5) : Fin 15 := ⟨5*k.val+i.val, by omega⟩
private def componentOf (j : Fin 15) : Fin 3 := ⟨j.val / 5, by omega⟩
private def knownWeight (a b : ℝ) : Fin 3 → ℝ := ![a,b,1-a-b]

noncomputable def fixedMoment (r : Row5) (x : Fin 15 → ℝ) (a b : ℝ) : ℝ :=
  modelMoment r (fixedInput x a b)

noncomputable def fixedJacobianAt {m : ℕ} (rows : Fin m → Row5) (x : Fin 15 → ℝ) (a b : ℝ) :
    Matrix (Fin m) (Fin 15) ℝ := (jacobianAt rows (fixedInput x a b)).submatrix id signalColumn

private theorem update_fixedInput {R : Type*} (x : Fin 15 → R) (a b t : R) (j : Fin 15) :
    fixedInput (Function.update x j t) a b = Function.update (fixedInput x a b) (signalColumn j) t := by
  funext k
  by_cases h : k = signalColumn j
  · subst k
    simp [fixedInput, signalColumn, j.isLt]
  · rw [Function.update_of_ne h]
    by_cases h15 : k.val < 15
    · have h' : (⟨k.val, h15⟩ : Fin 15) ≠ j := by
        intro hn
        exact h (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) hn))
      simp [fixedInput, h15, Function.update_of_ne h']
    · simp [fixedInput, h15]

/-- The fifteen retained polynomial Jacobian columns are precisely the partial
derivatives of the genuine measured map with fixed weights. -/
theorem knownCoordinate_hasDerivAt {m : ℕ} (rows : Fin m → Row5) (x : Fin 15 → ℝ)
    (a b : ℝ) (i : Fin m) (j : Fin 15) :
    HasDerivAt (fun t => fixedMoment (rows i) (Function.update x j t) a b)
      (fixedJacobianAt rows x a b i j) (x j) := by
  simpa only [fixedMoment, update_fixedInput, fixedJacobianAt, Matrix.submatrix_apply, id_eq,
      show fixedInput x a b (signalColumn j) = x j by simp [fixedInput, signalColumn, j.isLt]]
    using moment_coordinate_hasDerivAt rows (fixedInput x a b) i (signalColumn j)

private theorem fixedMoment_sum (r : Row5) (x : Fin 15 → ℝ) (a b : ℝ) :
    fixedMoment r x a b =
      ∑ k, knownWeight a b k * rowEntry r (fun i => x (signalIndex k i)) := by
  have hw : parameterWeight (fixedInput x a b) = knownWeight a b := by rfl
  have hs (k : Fin 3) (i : Fin 5) :
      parameterSignal (fixedInput x a b) k i = x (signalIndex k i) := by
    simp [parameterSignal, fixedInput, signalIndex, show 5*k.val+i.val < 15 by omega]
  simp only [fixedMoment, modelMoment, mixture, hw]
  exact Finset.sum_congr rfl fun k _ => congrArg (knownWeight a b k * rowEntry r ·) (funext (hs k))

private theorem change_weight_column {m : ℕ} (rows : Fin m → Row5) (x : Fin 15 → ℝ)
    (a b a₀ b₀ : ℝ) (i : Fin m) (j : Fin 15)
    (hn : knownWeight a₀ b₀ (componentOf j) ≠ 0) :
    fixedJacobianAt rows x a b i j =
      (knownWeight a b (componentOf j) / knownWeight a₀ b₀ (componentOf j)) *
        fixedJacobianAt rows x a₀ b₀ i j := by
  let ratio := knownWeight a b (componentOf j) / knownWeight a₀ b₀ (componentOf j)
  have hr : ratio * knownWeight a₀ b₀ (componentOf j) = knownWeight a b (componentOf j) :=
    div_mul_cancel₀ _ hn
  have hconstant : (fun t => fixedMoment (rows i) (Function.update x j t) a b -
        ratio * fixedMoment (rows i) (Function.update x j t) a₀ b₀) =
      fun _ : ℝ => fixedMoment (rows i) x a b - ratio * fixedMoment (rows i) x a₀ b₀ := by
    funext t
    simp only [fixedMoment_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = componentOf j
    · subst k
      simp only [← mul_assoc, hr, sub_self]
    · have hh (l : Fin 5) : signalIndex k l ≠ j := by
        intro h
        apply hk
        apply Fin.ext
        have hv := congrArg Fin.val h
        change 5*k.val+l.val = j.val at hv
        change k.val = j.val/5
        omega
      simp only [Function.update_of_ne (hh _)]
  have hderiv := (knownCoordinate_hasDerivAt rows x a b i j).sub
    ((knownCoordinate_hasDerivAt rows x a₀ b₀ i j).const_mul ratio)
  change HasDerivAt (fun t => fixedMoment (rows i) (Function.update x j t) a b -
    ratio * fixedMoment (rows i) (Function.update x j t) a₀ b₀) _ _ at hderiv
  rw [hconstant] at hderiv
  exact sub_eq_zero.mp (hderiv.unique (hasDerivAt_const _ _))

def auditSignalCoordinates (j : Fin 15) : ℝ := (auditPoint (signalColumn j) : ℝ)

private theorem auditSlice :
    fixedInput auditSignalCoordinates (1/6) (1/3) = (fun k => (auditPoint k : ℝ)) := by
  funext k
  by_cases h : k.val < 15
  · simp [fixedInput, auditSignalCoordinates, signalColumn, h]
  · have hv : k = 15 ∨ k = 16 := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt h) with he | he
      · exact Or.inl (Fin.ext he.symm)
      · exact Or.inr (Fin.ext (by omega))
    rcases hv with rfl | rfl
    · change (1/6 : ℝ) = ((1/6 : ℚ) : ℝ)
      norm_num
    · change (1/3 : ℝ) = ((1/3 : ℚ) : ℝ)
      norm_num

/-- Rescaling each component's five columns transports the given audit minor
to every choice of strictly positive normalized known weights. -/
theorem known_rank_all_positive
    (hdet : ((jacobianAt d4Rows (fun k => (auditPoint k : ℝ))).submatrix
      CertCase.known.pickRow CertCase.known.pickCol).det ≠ 0)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < 1-a-b) :
    (fixedJacobianAt d4Rows auditSignalCoordinates a b).rank = 15 := by
  let weightRatio : Fin 15 → ℝ := fun j =>
    knownWeight a b (componentOf j) / knownWeight (1/6) (1/3) (componentOf j)
  have href (k : Fin 3) : knownWeight (1/6) (1/3) k ≠ 0 := by fin_cases k <;> norm_num [knownWeight]
  have hnew (k : Fin 3) : knownWeight a b k ≠ 0 := by
    fin_cases k <;> first | exact ha.ne' | exact hb.ne' | exact hc.ne'
  have hratio (j : Fin 15) : weightRatio j ≠ 0 := div_ne_zero (hnew _) (href _)
  let select : Fin 15 → Fin 19 := CertCase.known.pickRow
  let A : Matrix (Fin 15) (Fin 15) ℝ := (jacobianAt d4Rows (fun k => (auditPoint k : ℝ))).submatrix
      CertCase.known.pickRow CertCase.known.pickCol
  let M := fixedJacobianAt d4Rows auditSignalCoordinates a b
  have hprod : M.submatrix select id = A * Matrix.diagonal weightRatio := by
    ext i j
    rw [Matrix.mul_diagonal]
    have hcol := change_weight_column d4Rows auditSignalCoordinates a b (1/6) (1/3)
      (CertCase.known.pickRow i) j (href _)
    simpa only [fixedJacobianAt, auditSlice, Matrix.submatrix_apply, id_eq, M, A, weightRatio, select,
      mul_comm] using hcol
  have hinv : IsUnit (M.submatrix select id) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    rw [hprod, Matrix.det_mul, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero hdet (Finset.prod_ne_zero_iff.mpr fun j _ => hratio j))
  have hr := Matrix.rank_of_isUnit _ hinv
  have hsmall := Matrix.rank_submatrix_le select (Equiv.refl _) M
  change (M.submatrix select id).rank ≤ M.rank at hsmall
  rw [hr, Fintype.card_fin] at hsmall
  exact Nat.le_antisymm M.rank_le_width hsmall

end Tier1
