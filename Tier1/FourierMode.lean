import Tier1.Defs
import Mathlib.RingTheory.RootsOfUnity.Complex

namespace Tier1

noncomputable section
/-- Unnormalized DFT at the root q. Frequency two is obtained by evaluating at q². -/
def fourier5 (q : ℂ) (x : Signal 5 ℝ) : ℂ := ∑ i, (x i : ℂ) * q ^ i.val

def negativeRoot5 : ℂ := Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I / 5))

theorem negativeRoot5_primitive : IsPrimitiveRoot negativeRoot5 5 := by
  unfold negativeRoot5
  rw [Complex.exp_neg]
  exact (Complex.isPrimitiveRoot_exp 5 (by decide)).inv

end
end Tier1
