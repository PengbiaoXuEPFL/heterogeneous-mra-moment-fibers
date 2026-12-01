import Tier1.L15Signals
import Tier1.TensorSymmetry
import Mathlib.Tactic.Ring

/-! # Exact tensor comparison for the two length-fifteen mixtures -/
namespace Tier1

/-- Unnormalized integer numerator, summed over both labels and all thirty poses. -/
private def crtTotal (side : Bool) (I : List (Fin 15)) : ℤ :=
  ∑ k : Fin 2, ∑ g : Pose 15, tensorMonomial (view g (crtInteger side k)) I

private theorem scale_monomial (x : Signal 15 ℤ) (I : List (Fin 15)) :
    tensorMonomial (fun j => (x j : ℚ) / 5) I = ((tensorMonomial x I : ℤ) : ℚ) * (1/5)^I.length := by
  induction I with
  | nil => simp [tensorMonomial]
  | cons i I ih =>
    simp only [tensorMonomial, ih, List.length_cons, pow_succ, Int.cast_mul]
    ring

private theorem crtMoment_eq_total (side : Bool) (I : List (Fin 15)) :
    crtMoment side I = (crtTotal side I : ℚ) * ((1/60) * (1/5)^I.length) := by
  have hs (g : Pose 15) (k : Fin 2) :
      tensorMonomial (view g (crtSignal side k)) I =
        ((tensorMonomial (view g (crtInteger side k)) I : ℤ) : ℚ) * (1/5)^I.length :=
    scale_monomial _ I
  simp only [crtMoment, mixture, dihedralEntry, crtTotal, hs, Int.cast_sum, ← Finset.sum_mul]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  change (1/2 : ℚ) * ((1/(2*15)) * (_ * _)) + (1/2) * ((1/(2*15)) * (_ * _)) = _
  ring

private theorem crtMoment_posed (side : Bool) (g : Pose 15) (I : List (Fin 15)) :
    crtMoment side (I.map (poseIndex g)) = crtMoment side I := by
  simp only [crtMoment, mixture, dihedralEntry_poseIndices]

private theorem crtMoment_permuted (side : Bool) {I J : List (Fin 15)} (h : I.Perm J) :
    crtMoment side I = crtMoment side J := by
  simp only [crtMoment, mixture, dihedralEntry_perm _ h]

set_option maxRecDepth 65536
set_option maxHeartbeats 20000000

private theorem anchored_one : crtTotal false [0] = crtTotal true [0] := by decide +kernel
private theorem anchored_two : ∀ a, crtTotal false [0,a] = crtTotal true [0,a] := by decide +kernel
private theorem anchored_three : ∀ a b, a ≤ b →
    crtTotal false [0,a,b] = crtTotal true [0,a,b] := by decide +kernel

private theorem anchored_four (a : Fin 15) : ∀ b c, a ≤ b → b ≤ c →
    crtTotal false [0,a,b,c] = crtTotal true [0,a,b,c] := by
  fin_cases a <;> decide +kernel

private theorem anchored_sorted {J : List (Fin 15)} (hd : J.length ≤ 3)
    (hs : J.Pairwise (· ≤ ·)) : crtTotal false (0::J) = crtTotal true (0::J) := by
  rcases J with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tail⟩⟩⟩⟩
  · exact anchored_one
  · exact anchored_two a
  · exact anchored_three a b (by simpa using hs)
  · simp at hs
    exact anchored_four a b c hs.1.1 hs.2
  · simp only [List.length_cons] at hd
    omega

/-- Equality for every ordered tensor entry of orders one through four. -/
theorem crtMoments_through_four (I : List (Fin 15)) (positive : 1 ≤ I.length)
    (order : I.length ≤ 4) : crtMoment false I = crtMoment true I := by
  cases I with
  | nil => simp at positive
  | cons a tail =>
    let g : Pose 15 := (-a, false)
    let T := tail.map (poseIndex g)
    let J := T.insertionSort (· ≤ ·)
    have ha : (a::tail).map (poseIndex g) = 0::T := by simp [g, poseIndex, T]
    have hp : (0::T).Perm (0::J) := (List.perm_insertionSort _ _).symm.cons 0
    have hj : J.length ≤ 3 := by
      have he := (List.perm_insertionSort (· ≤ ·) T).length_eq
      simp only [List.length_cons] at order
      simp [J, T] at he ⊢
      omega
    have eq := anchored_sorted hj (List.pairwise_insertionSort _ _)
    have canon (s : Bool) : crtMoment s (a::tail) = crtMoment s (0::J) := by
      rw [← crtMoment_posed s g (a::tail), ha]
      exact crtMoment_permuted _ hp
    rw [canon false, canon true, crtMoment_eq_total, crtMoment_eq_total, eq]

/-- The ordered fifth entry specified in §11, with left minus right sign. -/
theorem crt_fifth_difference :
    crtMoment false [0,0,0,1,2] - crtMoment true [0,0,0,1,2] = -(112/3125 : ℚ) := by
  decide +kernel

/-- The same fifth-coordinate difference after subtracting the common constant
background 2 from each signal, as used in the centered formula of §11. -/
theorem crt_centered_fifth_difference :
    mixture (fun _ => (1/2 : ℚ)) (fun k j => crtSignal false k j - 2)
        (fun x => dihedralEntry x [0,0,0,1,2]) -
      mixture (fun _ => (1/2 : ℚ)) (fun k j => crtSignal true k j - 2)
        (fun x => dihedralEntry x [0,0,0,1,2]) = -(112/3125 : ℚ) := by
  decide +kernel

end Tier1
