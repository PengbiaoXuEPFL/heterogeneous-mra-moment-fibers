import Tier1.Defs

/-! # The odd-length rational witness of §11
The integer numerators have common denominator five. Reflection of the
coefficient of the period-five pattern exchanges the two mixtures. -/
namespace Tier1

private def pattern3 (i : Fin 15) : ℤ := ![0, 1, -1] ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
private def pattern5 (i : Fin 15) : ℤ := ![0, 1, 0, 0, -1] ⟨i.val % 5, Nat.mod_lt _ (by decide)⟩

def crtInteger (mirror : Bool) (k : Fin 2) : Signal 15 ℤ := fun i =>
  let u : ℤ := ![4, -3] k
  let v : ℤ := ![3, 4] k
  10 + (if i = 0 then 20 else 0) + u * pattern3 i + (if mirror then -v else v) * pattern5 i

def crtSignal (mirror : Bool) (k : Fin 2) : Signal 15 ℚ :=
  fun j => (crtInteger mirror k j : ℚ) / 5

def crtMoment (mirror : Bool) (I : List (Fin 15)) : ℚ :=
  mixture (fun _ => 1/2) (crtSignal mirror) (fun x => dihedralEntry x I)

/-- All four length-fifteen signals have strictly positive rational entries. -/
theorem crtSignal_positive : ∀ side k j, 0 < crtSignal side k j := by decide +kernel

end Tier1
