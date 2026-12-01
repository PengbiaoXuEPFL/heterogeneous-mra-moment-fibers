import Tier1.L15Moments
import Tier1.L15SpectrumDistance
import Tier1.Realization

/-! # The rational witness in the real observation and distance model -/

namespace Tier1

noncomputable section

def realCrtSignal (mirror : Bool) (k : Fin 2) : Signal 15 ℝ :=
  fun j => (crtSignal mirror k j : ℝ)

def realCrtMoment (mirror : Bool) (I : List (Fin 15)) : ℝ :=
  mixture (fun _ => 1/2) (realCrtSignal mirror) (fun x => dihedralEntry x I)

theorem real_crt_positive (mirror : Bool) (k : Fin 2) (j : Fin 15) :
    0 < realCrtSignal mirror k j := by
  unfold realCrtSignal
  exact_mod_cast crtSignal_positive mirror k j

theorem cast_dihedralEntry {L : ℕ} [NeZero L] (x : Signal L ℚ) (I : List (Fin L)) :
    ((dihedralEntry x I : ℚ) : ℝ) = dihedralEntry (fun j => (x j : ℝ)) I := by
  have h (g : Pose L) : ((tensorMonomial (view g x) I : ℚ) : ℝ) =
      tensorMonomial (view g (fun j => (x j : ℝ))) I := map_tensorMonomial (Algebra.ofId ℚ ℝ) _ _
  simp [dihedralEntry, h]

theorem realCrtMoment_cast (mirror : Bool) (I : List (Fin 15)) :
    (crtMoment mirror I : ℝ) = realCrtMoment mirror I := by
  simp [crtMoment, realCrtMoment, mixture, cast_dihedralEntry]
  rfl

theorem real_crt_moments (I : List (Fin 15)) (lo : 1 ≤ I.length) (hi : I.length ≤ 4) :
    realCrtMoment false I = realCrtMoment true I := by
  rw [← realCrtMoment_cast, ← realCrtMoment_cast, crtMoments_through_four I lo hi]

theorem real_crt_gap : realCrtMoment false [0,0,0,1,2] - realCrtMoment true [0,0,0,1,2] =
    -(112/3125 : ℝ) := by
  rw [← realCrtMoment_cast, ← realCrtMoment_cast]
  rw [← Rat.cast_sub, crt_fifth_difference]
  norm_num

/-- The unnormalized DFT of each real-valued witness is nonzero at every frequency. -/
theorem real_crt_dft_ne_zero (side : Bool) (k : Fin 2) (f : Fin 15) :
    (∑ j : Fin 15, (realCrtSignal side k j : ℂ) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / 15)) ^ (f.val * j.val)) ≠ 0 := by
  simpa [realCrtSignal, crtDFT] using crt_dft_ne_zero side k f

private theorem cast_finite_inf {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → ℚ) :
    ((s.inf' hs f : ℚ) : ℝ) = s.inf' hs (fun i => (f i : ℝ)) :=
  map_finset_inf' (Rat.castOrderEmbedding (K := ℝ)).toOrderHom hs f

theorem cast_orbitDistSq {L : ℕ} [NeZero L] (x y : Signal L ℚ) :
    ((orbitDistSq x y : ℚ) : ℝ) = orbitDistSq (fun j => (x j : ℝ)) (fun j => (y j : ℝ)) := by
  unfold orbitDistSq
  rw [cast_finite_inf]
  congr 1
  funext g
  simp [poseCostSq, view]

/-- Both the finite minimum over poses and the finite minimum over label
permutations commute with the rational order embedding. -/
theorem cast_matchingDistSq {L K : ℕ} [NeZero L] [NeZero K] (x y : Fin K → Signal L ℚ) :
    ((matchingDistSq x y : ℚ) : ℝ) =
      matchingDistSq (fun k j => (x k j : ℝ)) (fun k j => (y k j : ℝ)) := by
  unfold matchingDistSq
  rw [cast_finite_inf]
  congr 1
  funext π
  simp [cast_orbitDistSq]

theorem real_crt_matchingDistSq : matchingDistSq (realCrtSignal false) (realCrtSignal true) = 16/25 := by
  unfold realCrtSignal
  rw [← cast_matchingDistSq, crt_matchingDistSq]
  norm_num

end
end Tier1
