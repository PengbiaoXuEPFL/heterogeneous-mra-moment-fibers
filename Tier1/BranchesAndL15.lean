import Tier1.L15Real
import Tier1.RationalBranchPoint
import Tier1.FourierInversion
import Tier1.FourierReadout
import Tier1.L15Moments
import Tier1.L15SpectrumDistance

namespace Tier1

/-- The two positive rational mixtures are inequivalent even when weights
are ignored in selecting the optimal matching. -/
theorem crt_inequivalent :
    ¬ MixtureOrbitEquivalent (crtSignal false) (crtSignal true) (fun _ => 1/2) (fun _ => 1/2) := by
  letI : Fintype (Equiv.Perm (Fin 2)) := fintypePerm
  rintro ⟨π,h⟩
  have hb : matchingDistSq (crtSignal false) (crtSignal true) ≤ 0 := by
    unfold matchingDistSq
    apply Finset.inf'_le_of_le _ (Finset.mem_univ π)
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply Finset.sum_nonpos
    intro k _
    obtain ⟨g, hg⟩ := (h k).2
    unfold orbitDistSq
    apply Finset.inf'_le_of_le _ (Finset.mem_univ g)
    simp [poseCostSq, hg]
  rw [crt_matchingDistSq] at hb
  norm_num at hb

/-- Positive physical signals realizing the labelled relative-sign choices. -/
noncomputable def branchSignals (S : Finset (Fin 3)) (i : Fin 3) : Signal 5 ℝ :=
  inverseFourier5 (branchDC i) (paperZ₁ (decide (i ∈ S))) (paperZ₂ (decide (i ∈ S)))

noncomputable def measuredFourth (S : Finset (Fin 3)) (t : FourIndices) : ℝ :=
  mixture branchWeights (branchSignals S)
    (fun y => dihedralEntry y [t.1,t.2.1,t.2.2.1,t.2.2.2])

private theorem physical_readout (S : Finset (Fin 3)) :
    selectorReadout negativeRoot5 (measuredFourth S) =
      ∑ i, branchWeights i * selectorT (paperZ₁ (decide (i ∈ S))) (paperZ₂ (decide (i ∈ S))) := by
  unfold measuredFourth
  rw [selector_from_measured _ negativeRoot5_primitive.pow_eq_one
    (negativeRoot5_primitive.norm'_eq_one (by decide))]
  simp only [branchSignals, fourier_inverse_first, fourier_inverse_second]

/-- Every nonempty labelled flip changes an actual measured tensor entry. -/
theorem seven_measured_tensors_differ (S : Finset (Fin 3)) (hS : S.Nonempty) :
    ∃ t : FourIndices, measuredFourth ∅ t ≠ measuredFourth S t := by
  by_contra! h
  have he := congrArg (selectorReadout negativeRoot5) (funext h)
  rw [physical_readout, physical_readout] at he
  have lt := paper_seven_mixture_differences S hS
  simp at he
  exact lt.ne he

end Tier1
