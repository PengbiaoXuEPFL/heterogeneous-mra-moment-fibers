# Odd-length folded moment tensors

Tier1C/PMRABridge.lean relates cyclic shifts followed by folding to the
linear pushforward of a dihedral invariant tensor, and transports equality
of mixed moments under injectivity. Tier1C/PMRAOrder3And4.lean implements
the degree-three and degree-four elimination arguments and the exact
boundary identities. Tier1C/PMRAKernels.lean contains the small-length
matrix and kernel certificates. The script `verification/PrintAxiomsTier1C.lean`
imports `Tier1C` (all three modules) and audits 92 declarations. To build this
part and print its axiom report run

~~~sh
lake build Tier1C
lake env lean verification/PrintAxiomsTier1C.lean
~~~

The generators for the boundary, chart and rank certificates are under
scripts/generate_pmra_*.py. Each accepts --check. Running verify_all.sh
from the project root checks the generators and recomputes the independent
Python audit of the fold map. The definition and audit line numbers are in
verification/declarations.tsv under the library name Tier1C.
