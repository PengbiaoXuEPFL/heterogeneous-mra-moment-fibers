import Tier1.RankLowerBounds
import Tier1.Readouts
import Tier1.BranchesAndL15

/-! # Finite Tier 1 conclusions

The five rank equalities share a single nonempty principal open set of the
normalized real parameter space. The explicit branch and ghost statements
refer to the physical group-averaged measurement maps. -/
namespace Tier1

open MvPolynomial

/-- Every maximal polynomial minor vanishes, including after specialization
to the singular Hankel locus. -/
theorem main_rank_defect :
    (∀ r : Fin 17 → Fin 19, ∀ c : Fin 17 → Fin 17,
      ((formalJacobian d4Rows).submatrix r c).det = 0) ∧
    (∀ θ : Fin 17 → ℝ, (jacobianAt d4Rows θ).rank ≤ 16) :=
  ⟨d4_all_maximal_minors_zero, d4_rank_everywhere⟩

/-- The explicit audit point and every other point of this principal open set
have the five certified ranks in the order of the rank-control table. -/
theorem main_five_ranks :
    aeval (fun j => (auditPoint j : ℝ)) rankLocusPolynomial ≠ 0 ∧
    ∀ θ : Fin 17 → ℝ, aeval θ rankLocusPolynomial ≠ 0 →
      (jacobianAt d4Rows θ).rank = 16 ∧ (jacobianAt d5Rows θ).rank = 17 ∧
      (signalJacobianAt θ).rank = 15 ∧ (jacobianAt c4Rows θ).rank = 17 ∧
      (jacobianAt fold4Rows θ).rank = 13 :=
  ⟨audit_real_in_rank_locus, five_ranks_on_locus⟩

/-- Every competitor at the paper's Fourier witness is physically realized
with positive samples and separated by measured fourth moments. The cleared
conditions also hold at a common point with rational time samples. -/
theorem main_branch_separation :
    (∀ S k j, 0 < branchSignals S k j) ∧
    (∀ S : Finset (Fin 3), S.Nonempty → ∃ t, measuredFourth ∅ t ≠ measuredFourth S t) ∧
    (∀ k j, 0 < rationalTimeSignal k j) ∧
    (∀ S : Finset (Fin 3), S.Nonempty →
      flipNumerator branchWeights
        (fun k => fourier5 negativeRoot5 (fun j => (rationalTimeSignal k j : ℝ)))
        (fun k => fourier5 (negativeRoot5^2) (fun j => (rationalTimeSignal k j : ℝ))) S ≠ 0) :=
  ⟨fun _ k j => paper_signals_positive k _ j, seven_measured_tensors_differ,
    rationalTimeSignal_positive, rational_time_seven_nonzero⟩

/-- Complete finite counterexample with the unnormalized DFT and original
Euclidean coordinates. The difference is the left mixture minus the right. -/
theorem main_l15_ghost :
    (∀ s k j, 0 < crtSignal s k j) ∧
    (∀ s k f, crtDFT s k f ≠ 0) ∧
    (∀ I : List (Fin 15), 1 ≤ I.length → I.length ≤ 4 → crtMoment false I = crtMoment true I) ∧
    crtMoment false [0,0,0,1,2] - crtMoment true [0,0,0,1,2] = -(112/3125 : ℚ) ∧
    matchingDistSq (crtSignal false) (crtSignal true) = 16/25 ∧
    ¬ MixtureOrbitEquivalent (crtSignal false) (crtSignal true) (fun _ => 1/2) (fun _ => 1/2) :=
  ⟨crtSignal_positive, crt_dft_ne_zero, crtMoments_through_four, crt_fifth_difference,
    crt_matchingDistSq, crt_inequivalent⟩

end Tier1
