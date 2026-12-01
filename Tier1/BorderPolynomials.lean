import Tier1.UpperCalculus
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.FinCases

namespace Tier1

open MvPolynomial
noncomputable section

/-- In the sixteen base coordinates, entries 0 through 3 are the moments of
the first four powers of the signal sum. -/
def momentH {R : Type*} [One R] (y : Fin 16 → R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, y 0, y 1; y 0, y 1, y 2; y 1, y 2, y 3]

/-- The P and Q borders are three successive mixed moments each. -/
def momentB {R : Type*} (y : Fin 16 → R) (q : Bool) : Fin 3 → R :=
  if q then ![y 7, y 8, y 9] else ![y 4, y 5, y 6]

def cofactorContraction {R : Type*} [CommRing R] (y : Fin 16 → R) (i : Fin 3) : R :=
  ∑ u, ∑ v, momentB y (i == 2) u * (momentH y).adjugate u v * momentB y (i != 0) v

abbrev BasePolynomial := MvPolynomial (Fin 16) ℚ

def hankelDet : BasePolynomial := (momentH X).det

def borderNumerator (i : Fin 3) : BasePolynomial := cofactorContraction X i

private theorem map_momentH {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (y : Fin 16 → R) :
    (momentH y).map f = momentH (fun j => f (y j)) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [momentH]

private theorem map_momentB {R S : Type*} (f : R → S) (y : Fin 16 → R) (q : Bool)
    (j : Fin 3) : f (momentB y q j) = momentB (fun k => f (y k)) q j := by
  cases q <;> fin_cases j <;> rfl

theorem aeval_hankelDet {R : Type*} [CommRing R] [Algebra ℚ R] (y : Fin 16 → R) :
    aeval y hankelDet = (momentH y).det := by
  rw [hankelDet, AlgHom.map_det]
  have h := map_momentH (aeval y).toRingHom (X : Fin 16 → BasePolynomial)
  simpa using congrArg Matrix.det h

theorem aeval_borderNumerator {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : Fin 16 → R) (i : Fin 3) :
    aeval y (borderNumerator i) = cofactorContraction y i := by
  have h := (aeval y).map_adjugate (momentH (X : Fin 16 → BasePolynomial))
  have hH := map_momentH (aeval y).toRingHom (X : Fin 16 → BasePolynomial)
  have hh : (momentH (X : Fin 16 → BasePolynomial)).map (aeval y) = momentH y := by
    simpa using hH
  change ((momentH X).adjugate.map (aeval y)) = ((momentH X).map (aeval y)).adjugate at h
  rw [hh] at h
  simp only [borderNumerator, cofactorContraction, map_sum, map_mul]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [map_momentB (aeval y), map_momentB (aeval y)]
  simp only [aeval_X]
  rw [← h]
  rfl

/-- Three rows ordered PP, PQ, QQ and their partials in the corresponding
three independent lower-right coordinates. -/
theorem output_border_jacobian :
    (fun i j : Fin 3 => pderiv (Sum.inr j)
      (borderEquation hankelDet (borderNumerator i) i)) =
      (rename (Sum.inl : Fin 16 → Fin 16 ⊕ Fin 3) hankelDet) • (1 : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 16 ⊕ Fin 3) ℚ)) := by
  funext i j
  rw [borderEquation_partial]
  by_cases h : i = j <;> simp [h]

end
end Tier1
