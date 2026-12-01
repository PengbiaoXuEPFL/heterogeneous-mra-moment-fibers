import Tier1.HankelWitness

namespace Tier1

/-- The common rank witness lies in the strictly positive probability model.
The three DC components retain their labels in the order used by the audit. -/
theorem audit_positive_normalized :
    (∀ k i, 0 < parameterSignal auditPoint k i) ∧
    (∀ k, 0 < parameterWeight auditPoint k) ∧
    (∑ k, parameterWeight auditPoint k) = 1 ∧
    (∀ k, signalS (parameterSignal auditPoint k) = ![21, 14, 19] k) := by
  decide +kernel

end Tier1
