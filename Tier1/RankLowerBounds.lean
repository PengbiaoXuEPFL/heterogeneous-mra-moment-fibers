import Tier1.KnownWeights
import Tier1.AuditPoint
import Tier1.CertificateAlignment
import Tier1.MinorRank
import Tier1.FoldRank
import Tier1.RankUpperBound

namespace Tier1

open MvPolynomial
noncomputable section

/-- One maximal-rank witness polynomial for each of the five models. -/
def minorPolynomial (c : CertCase) : ParameterPolynomial :=
  ((formalJacobian c.rows).submatrix c.pickRow c.pickCol).det

theorem eval_minorPolynomial {F : Type*} [Field F] [Algebra ℚ F]
    (c : CertCase) (θ : Fin 17 → F) :
    aeval θ (minorPolynomial c) = ((jacobianAt c.rows θ).submatrix c.pickRow c.pickCol).det :=
  (aeval θ).map_det _

theorem certified_determinants (c : CertCase) :
    c.A.det ≠ 0 ∧ (c.A.map (Int.cast : ℤ → ℝ)).det ≠ 0 :=
  ⟨integer_det_ne_zero _ _ (cert_inverse c), real_det_ne_zero _ _ (cert_inverse c)⟩

theorem actual_minor_ne_zero (c : CertCase) :
    ((jacobianAt c.rows auditPoint).submatrix c.pickRow c.pickCol).det ≠ 0 := by
  have h : (c.A.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change ((Int.castRingHom ℚ).mapMatrix c.A).det ≠ 0
    rw [← (Int.castRingHom ℚ).map_det c.A]
    change (c.A.det : ℚ) ≠ 0
    exact_mod_cast (certified_determinants c).1
  change (c.A.map (Int.cast : ℤ → ℚ)).det ≠ 0 at h
  rw [certificate_source, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

theorem certificate_source_real (c : CertCase) :
    c.A.map (Int.cast : ℤ → ℝ) =
      (60 : ℝ) • (jacobianAt c.rows (fun j => (auditPoint j : ℝ))).submatrix c.pickRow c.pickCol := by
  rw [jacobianAt_ratCast]
  apply Matrix.ext
  intro i j
  have h := congrFun (congrFun (certificate_source c) i) j
  change (c.A i j : ℚ) = 60 * _ at h
  change (c.A i j : ℝ) = 60 * (↑((jacobianAt c.rows auditPoint) (c.pickRow i) (c.pickCol j)) : ℝ)
  exact_mod_cast h

theorem actual_real_minor_ne_zero (c : CertCase) :
    ((jacobianAt c.rows (fun j => (auditPoint j : ℝ))).submatrix c.pickRow c.pickCol).det ≠ 0 := by
  have h := (certified_determinants c).2
  rw [certificate_source_real, Matrix.det_smul] at h
  exact right_ne_zero_of_mul h

theorem known_positive_weights_rank (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < 1 - a - b) :
    (fixedJacobianAt d4Rows auditSignalCoordinates a b).rank = 15 :=
  known_rank_all_positive (actual_real_minor_ne_zero .known) a b ha hb hc

/-- The fixed-weight Jacobian has only the fifteen signal columns. -/
def signalJacobianAt {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F) :
    Matrix (Fin 19) (Fin 15) F :=
  (jacobianAt d4Rows θ).submatrix id (Fin.castLE (by decide))

theorem rank_lower_at {F : Type*} [Field F] [Algebra ℚ F] (c : CertCase) (θ : Fin 17 → F)
    (h : aeval θ (minorPolynomial c) ≠ 0) : c.size ≤ (jacobianAt c.rows θ).rank := by
  rw [eval_minorPolynomial] at h
  have hf := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  simpa only [hf, Fintype.card_fin] using selected_rank_le (jacobianAt c.rows θ) c.pickRow c.pickCol

theorem known_rank_lower_at {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F)
    (h : aeval θ (minorPolynomial .known) ≠ 0) : 15 ≤ (signalJacobianAt θ).rank := by
  rw [eval_minorPolynomial] at h
  let M := signalJacobianAt θ
  have hn : (M.submatrix (CertCase.known.pickRow) (id : Fin 15 → Fin 15)).det ≠ 0 := h
  have hf := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn))
  simpa only [hf, Fintype.card_fin] using selected_rank_le M CertCase.known.pickRow id

/-- A common principal open set for the five rank statements. -/
def rankLocusPolynomial : ParameterPolynomial :=
  minorPolynomial .d4 * minorPolynomial .d5 * minorPolynomial .known *
    minorPolynomial .c4 * minorPolynomial .fold

theorem audit_in_rank_locus : aeval auditPoint rankLocusPolynomial ≠ 0 := by
  simp only [rankLocusPolynomial, map_mul, eval_minorPolynomial]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (actual_minor_ne_zero _)
    (actual_minor_ne_zero _)) (actual_minor_ne_zero _)) (actual_minor_ne_zero _)) (actual_minor_ne_zero _)

theorem five_ranks_on_locus {F : Type*} [Field F] [Algebra ℚ F] (θ : Fin 17 → F)
    (h : aeval θ rankLocusPolynomial ≠ 0) :
    (jacobianAt d4Rows θ).rank = 16 ∧ (jacobianAt d5Rows θ).rank = 17 ∧
    (signalJacobianAt θ).rank = 15 ∧ (jacobianAt c4Rows θ).rank = 17 ∧
    (jacobianAt fold4Rows θ).rank = 13 := by
  simp only [rankLocusPolynomial, map_mul, ne_eq, mul_eq_zero, not_or] at h
  exact ⟨le_antisymm (d4_rank_everywhere θ) (rank_lower_at .d4 θ h.1.1.1.1),
    le_antisymm (Matrix.rank_le_width _) (rank_lower_at .d5 θ h.1.1.1.2),
    le_antisymm (Matrix.rank_le_width _) (known_rank_lower_at θ h.1.1.2),
    le_antisymm (Matrix.rank_le_width _) (rank_lower_at .c4 θ h.1.2),
    le_antisymm (fold_rank_everywhere θ) (rank_lower_at .fold θ h.2)⟩

theorem audit_real_in_rank_locus :
    aeval (fun j => (auditPoint j : ℝ)) rankLocusPolynomial ≠ 0 := by
  have eq := comp_aeval_apply auditPoint (Algebra.ofId ℚ ℝ) rankLocusPolynomial
  rw [← show (Algebra.ofId ℚ ℝ) (aeval auditPoint rankLocusPolynomial) =
    aeval (fun j => (auditPoint j : ℝ)) rankLocusPolynomial from eq]
  exact (map_ne_zero (Algebra.ofId ℚ ℝ)).mpr audit_in_rank_locus

end
end Tier1
