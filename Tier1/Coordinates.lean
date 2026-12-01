import Tier1.AdaptedMoments
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace Tier1

variable {R : Type*} [CommRing R] [Algebra ℚ R]

private def baseNumerator : Fin 19 → Fin 16 → ℤ :=
  ![![4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, -2, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, -2, 0, 0, 6, 0, 0, 0, 0, 60, 60, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -20, -10, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, -1, 0, 0, -2, 0, -10, -20, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0, 0],
    ![0, 0, 0, -2, 0, 0, 4, 0, 0, 8, 0, 0, 0, 80, 80, 160],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 20, 0, -10, 10],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -20, -10, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -40, 0, -40],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -20, 0, 0, -10],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0, 0],
    ![0, 0, 0, 1, 0, 0, -2, 0, 0, -4, 0, 0, 0, 0, -40, -40],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20]]

private def extraNumerator : Fin 19 → Fin 3 → ℤ :=
  ![![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![0, 0, 0],
    ![2, -8, -16],
    ![0, 3, 2],
    ![-1, -2, 0],
    ![0, 0, 4],
    ![0, -1, -2],
    ![0, 0, 0],
    ![0, 0, 0],
    ![1, 4, 4],
    ![0, 0, 0],
    ![0, 0, 0]]

def baseCoeff (i : Fin 19) (j : Fin 16) : ℚ := (baseNumerator i j : ℚ) * (1/20)

def extraCoeff (i : Fin 19) (j : Fin 3) : ℚ := (extraNumerator i j : ℚ) * (1/20)

private def orbitTotal (x : Signal 5 R) (i : Fin 19) : R :=
  ∑ g : Pose 5, tensorMonomial (view g x) (d5Indices (i.castLE (by decide)))

private def scaledBase (x : Signal 5 R) : Fin 16 → R :=
  let s := signalS x
  let p := signalP x
  let q := signalQ x
  ![10*s, 10*s^2, 10*s^3, 10*s^4, 10*p, 10*s*p, 10*s^2*p, 10*q, 10*s*q,
    10*s^2*q, orbitTotal x 7, orbitTotal x 8, orbitTotal x 14, orbitTotal x 15,
    orbitTotal x 17, orbitTotal x 18]

private theorem ten_raw (x : Signal 5 R) (i : Fin 19) :
    10 * rowEntry (d4Rows i) x = orbitTotal x i := by
  change 10 * (algebraMap ℚ R (1 / (2*(5:ℚ))) * _) = _
  have h := congrArg (algebraMap ℚ R) (show (10:ℚ) * (1/(2*5)) = 1 by norm_num)
  rw [← mul_assoc, show (10:R) * algebraMap ℚ R (1/(2*5)) = 1 from
    by simpa only [map_mul, map_ofNat, map_one] using h, one_mul]
  rfl

private theorem ten_base (x : Signal 5 R) (j : Fin 16) :
    10 * baseFeature x j = scaledBase x j := by
  fin_cases j <;> first | rfl | exact ten_raw x _ | simp [baseFeature, scaledBase, mul_assoc]

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

private def IntegralRow (i : Fin 19) (x : Signal 5 R) : Prop :=
    20 * orbitTotal x i =
      (∑ j : Fin 16, (baseNumerator i j : R) * scaledBase x j) +
        ∑ j : Fin 3, (extraNumerator i j : R) * (10 * extraFeature x j)

omit [Algebra ℚ R] in
set_option linter.unusedSimpArgs false in
private theorem integral_readout (i : Fin 19) (x : Signal 5 R) :
    20 * orbitTotal x i =
      (∑ j : Fin 16, (baseNumerator i j : R) * scaledBase x j) +
        ∑ j : Fin 3, (extraNumerator i j : R) * (10 * extraFeature x j) := by
  change IntegralRow i x
  fin_cases i <;> first
    | change IntegralRow 0 x
    | change IntegralRow 1 x
    | change IntegralRow 2 x
    | change IntegralRow 3 x
    | change IntegralRow 4 x
    | change IntegralRow 5 x
    | change IntegralRow 6 x
    | change IntegralRow 7 x
    | change IntegralRow 8 x
    | change IntegralRow 9 x
    | change IntegralRow 10 x
    | change IntegralRow 11 x
    | change IntegralRow 12 x
    | change IntegralRow 13 x
    | change IntegralRow 14 x
    | change IntegralRow 15 x
    | change IntegralRow 16 x
    | change IntegralRow 17 x
    | change IntegralRow 18 x
  all_goals
    unfold IntegralRow
    norm_num [Fin.sum_univ_succ, baseNumerator, extraNumerator]
    simp only [orbitTotal, d5Indices, Fin.reduceCastLE, Matrix.cons_val, tensorMonomial, view,
    poseIndex, mul_one, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
    Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.reduceAdd, Fin.reduceSub, Fin.reduceSucc, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_empty, Finset.sum_singleton, add_zero, Finset.univ_eq_empty, Matrix.cons_val_zero,
    Int.cast_zero, scaledBase, signalS, signalP, signalQ, zero_mul, Matrix.cons_val_one,
    Int.cast_neg, Int.cast_one, neg_mul, one_mul, Int.cast_ofNat, extraFeature]
    all_goals ring

private theorem single_readout (i : Fin 19) (x : Signal 5 R) :
    rowEntry (d4Rows i) x =
      (∑ j : Fin 16, algebraMap ℚ R (baseCoeff i j) * baseFeature x j) +
        ∑ j : Fin 3, algebraMap ℚ R (extraCoeff i j) * extraFeature x j := by
  let q : R := algebraMap ℚ R (1/200)
  have q200 : q * 200 = 1 := by
    have h := congrArg (algebraMap ℚ R) (show (1/200 : ℚ)*200 = 1 by norm_num)
    simpa only [map_mul, map_ofNat, map_one, q] using h
  have q10 : q * 10 = algebraMap ℚ R (1/20) := by
    have h := congrArg (algebraMap ℚ R) (show (1/200 : ℚ)*10 = 1/20 by norm_num)
    simpa only [map_mul, map_ofNat, q] using h
  calc
    rowEntry (d4Rows i) x = q * (20 * orbitTotal x i) := by
      rw [← ten_raw]
      calc
        _ = (q*200) * rowEntry (d4Rows i) x := by rw [q200, one_mul]
        _ = _ := by ring
    _ = _ := by
      rw [integral_readout, mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j _
        rw [← ten_base, baseCoeff, map_mul, map_intCast, ← q10]
        ring
      · apply Finset.sum_congr rfl
        intro j _
        rw [extraCoeff, map_mul, map_intCast, ← q10]
        ring

/-- Every group-averaged coordinate is a fixed rational linear combination of
the sixteen base moments and the three bordered Gram entries. -/
theorem raw_from_adapted (i : Fin 19) (θ : Fin 17 → R) :
    modelMoment (d4Rows i) θ =
      (∑ j : Fin 16, algebraMap ℚ R (baseCoeff i j) * baseMom θ j) +
        ∑ j : Fin 3, algebraMap ℚ R (extraCoeff i j) * extraMom θ j := by
  simp only [modelMoment, baseMom, extraMom, mixture, single_readout, mul_add,
    Finset.mul_sum, Finset.sum_add_distrib]
  congr 1 <;> rw [Finset.sum_comm] <;>
    apply Finset.sum_congr rfl <;> intro j _ <;>
    apply Finset.sum_congr rfl <;> intro k _ <;> ring

end Tier1
