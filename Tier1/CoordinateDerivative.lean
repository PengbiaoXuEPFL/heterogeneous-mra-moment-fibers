import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

namespace Tier1

open MvPolynomial

/-- Vary only the chosen real coordinate. The formal partial of a rational polynomial
evaluates to the ordinary derivative along that coordinate line. -/
theorem polynomial_coordinate_hasDerivAt {n : ℕ} (p : MvPolynomial (Fin n) ℚ)
    (θ : Fin n → ℝ) (j : Fin n) :
    HasDerivAt (fun t : ℝ => aeval (Function.update θ j t) p)
      (aeval θ (pderiv j p)) (θ j) := by
  induction p using MvPolynomial.induction_on with
  | C r => simpa [pderiv_C] using (hasDerivAt_const (θ j) (algebraMap ℚ ℝ r))
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp =>
    by_cases h : i = j
    · subst i
      simpa [pderiv_mul, Pi.mul_def, add_comm, mul_comm] using hp.mul (hasDerivAt_id' (θ j))
    · simpa [pderiv_mul, h, Function.update_of_ne, mul_comm] using hp.mul_const (θ i)

end Tier1
