# Tier 1 theorem index

This project uses Lean 4.27.0 and Mathlib v4.27.0. Each tensor entry is a group average for the chosen observation model. Parameter and tensor indices start at 0. The numerical determinants for unprojected data in §10 of the report use sums of distinct orbit monomials. Each row therefore differs from the corresponding group-average coordinate by its orbit size.

## Building and reproducing the results

Run `bash verify_all.sh` from the repository root to reproduce all checks. To repeat just the Lean build and the first axiom audit, run the commands below. Elan selects the version specified in the repository’s `lean-toolchain` file.

```sh
lean --version
lake build
lake env lean verification/PrintAxioms.lean
```

The two generators reconstruct the [integer matrices and their inverses modulo 101](scripts/generate_witness.py) and the [rational Bézout coefficients](scripts/generate_bezout.py), respectively. The first uses the Python standard library. The second uses SymPy and NumPy.

The build logs cover the [definitions](verification/01-definitions.log), the [global upper bound](verification/02-upper-bound.log), the [five rank certificates](verification/03-lower-bounds.log), and the [branch and length-fifteen witnesses](verification/04-branches-and-l15.log). The [final build log](verification/final-build.log) and the [axiom report for each theorem](verification/axioms.log) are also available.

## Definitions and coordinates

| Lean definition | Report section | Convention |
|---|---|---|
| `Tier1.poseIndex`, `Tier1.view`, `Tier1.poseEquiv` | [§1, Model](paper/discovery_report.md#L9) | The shifts and reflections enumerate every element of Mathlib’s dihedral group. |
| `Tier1.shiftView`, `Tier1.fold5` | [§12, Folding at odd lengths](paper/discovery_report.md#L406) | A shift subtracts its offset from the index. Folding pairs the indices ±1 and ±2, respectively. |
| `Tier1.dihedralEntry`, `Tier1.cyclicEntry`, `Tier1.foldedEntry` | [§1](paper/discovery_report.md#L9), [§10](paper/discovery_report.md#L225), [§12](paper/discovery_report.md#L406) | Tensor entries with repeated indices retain the multiplicity of each group element in the average. |
| `Tier1.MixtureOrbitEquivalent`, `Tier1.matchingDistSq` | [§1, Equivalence and distance](paper/discovery_report.md#L17) | Component labels may be permuted, and each component is aligned independently. The squared Euclidean distance is averaged over components only. |
| `Tier1.modelMoment`, `Tier1.momentPolynomial`, `Tier1.formalJacobian`, `Tier1.jacobianAt` | [§10, Lower bounds verified by integer arithmetic](paper/discovery_report.md#L271) | The first 15 columns represent the three signals. The final two columns represent the free weights. |

## Main results

| Result in the report | Lean declarations |
|---|---|
| §10, Global fourth-order rank defect for three components | `Tier1.d4_all_maximal_minors_zero` gives an identity in the parameter ring. `Tier1.ordered_d4_rank_everywhere` covers any ordered coordinates through order four. |
| §§10 and 12, Five generic ranks and the verification point | `Tier1.five_ranks_on_locus` proves all five equalities on a common principal open set. `Tier1.audit_real_in_rank_locus` gives a real point in this set. `Tier1.known_positive_weights_rank` allows arbitrary strictly positive known weights. |
| §10, A fourth-order scalar selects the branch after fifth-order demixing | `Tier1.cleared_branch_difference` gives the difference after clearing denominators, `Tier1.selector_from_measured` gives the tensor contraction for the measured scalar, and `Tier1.paper_seven_mixture_differences` gives the seven strict inequalities. |
| §11, Odd-length full-spectrum counterexample at $L=15$ | `Tier1.crt_dft_ne_zero`, `Tier1.crtMoments_through_four`, `Tier1.crt_fifth_difference`, `Tier1.crt_matchingDistSq` |

All five certificates use $A=60J_{I,C}$. The two orbit-sum normalization theorems cover all 35 dihedral representatives and all 25 cyclic representatives, row by row. The integer witnesses reproduce the residues modulo 101 in the table. Lean proves that each determinant is nonzero using an explicit right inverse.

| Model | Rows (from 0) | Columns (from 0) | Minor size | $\det(A)\bmod 101$ |
|---|---|---|---:|---:|
| $D_5$, unknown weights, through order four | 0–15 | 0–15 | 16 | 36 |
| $D_5$, unknown weights, through order five | 0–15, 19 | 0–16 | 17 | 34 |
| $D_5$, known weights, through order four | 0–14 | 0–14 | 15 | 96 |
| $C_5$, unknown weights, through order four | 0–16 | 0–16 | 17 | 76 |
| Five-site fold, through order four | 0, 2–13 | 0–12 | 13 | 73 |

The branch witnesses admit two coordinate descriptions. The Fourier coefficients $a,b$ in the report have rational real and imaginary parts, and their inverse transforms are strictly positive real signals. The theorem `Tier1.rational_time_seven_nonzero` also gives three signals whose time-domain samples are all positive rational numbers. For the original $L=15$ signals, the fifth-order difference is the left mixture minus the right mixture. Subtracting 2 from every time-domain sample gives the same fifth-order difference, as shown by `Tier1.crt_centered_fifth_difference`.

## Theorem-by-theorem index

Links point to the first line of each Lean declaration and the corresponding passage in the report. Names marked “local” are visible only within their source module. Each auxiliary algebraic lemma is listed with the argument that uses it.

### Definitions and coordinates

| Lean theorem | Report section and lines |
|---|---|
| [`Tier1.shiftView_zero`](Tier1/Actions.lean#L28) | [§1, Model and finite group action, L9–24](paper/discovery_report.md#L9) |
| [`Tier1.shiftView_add`](Tier1/Actions.lean#L32) | [§1, Model and finite group action, L9–24](paper/discovery_report.md#L9) |
| [`Tier1.shiftView_eq_view`](Tier1/Actions.lean#L37) | [§1, Model and finite group action, L9–24](paper/discovery_report.md#L9) |
| [`Tier1.view_one`](Tier1/Actions.lean#L52) | [§1, Model and finite group action, L9–24](paper/discovery_report.md#L9) |
| [`Tier1.view_mul`](Tier1/Actions.lean#L57) | [§1, Model and finite group action, L9–24](paper/discovery_report.md#L9) |
| [`Tier1.mem_degreeTuples`](Tier1/OrbitIndex.lean#L18) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.d5Indices_eq_enumeration`](Tier1/OrbitIndex.lean#L51) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.d4Rows_eq_enumeration`](Tier1/OrbitIndex.lean#L55) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.c4Indices_eq_enumeration`](Tier1/OrbitIndex.lean#L60) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.fold4Rows_eq_enumeration`](Tier1/OrbitIndex.lean#L64) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`table_covers` (local)](Tier1/OrbitIndex.lean#L73) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.d5Indices_cover`](Tier1/OrbitIndex.lean#L93) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.c4Indices_cover`](Tier1/OrbitIndex.lean#L98) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.map_tensorMonomial`](Tier1/Realization.lean#L9) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.map_rowEntry`](Tier1/Realization.lean#L16) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.map_modelMoment`](Tier1/Realization.lean#L23) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.aeval_momentPolynomial`](Tier1/Realization.lean#L33) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.moment_coordinate_hasDerivAt`](Tier1/Realization.lean#L37) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.polynomial_coordinate_hasDerivAt`](Tier1/CoordinateDerivative.lean#L11) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`d5_fibers` (local)](Tier1/OrbitNormalization.lean#L25) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |
| [`c5_fibers` (local)](Tier1/OrbitNormalization.lean#L32) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |
| [`uniform_image_sum` (local)](Tier1/OrbitNormalization.lean#L39) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |
| [`sorted_monomial` (local)](Tier1/OrbitNormalization.lean#L58) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |
| [`Tier1.d5_orbit_sum_normalization`](Tier1/OrbitNormalization.lean#L65) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |
| [`Tier1.c5_orbit_sum_normalization`](Tier1/OrbitNormalization.lean#L75) | [§10, Orbit-size factor relating the sum of distinct orbit monomials to the group average, L271](paper/discovery_report.md#L271) |

### Global fourth-order upper bound

| Lean theorem | Report section and lines |
|---|---|
| [`Tier1.det_through_three`](Tier1/Gram.lean#L18) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.gram_minor`](Tier1/Gram.lean#L31) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.weightedGram_apply`](Tier1/Gram.lean#L43) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.bordered_det`](Tier1/Gram.lean#L56) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.weighted_border`](Tier1/Gram.lean#L63) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`ten_raw` (local)](Tier1/Coordinates.lean#L67) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`ten_base` (local)](Tier1/Coordinates.lean#L75) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`integral_readout` (local)](Tier1/Coordinates.lean#L89) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`single_readout` (local)](Tier1/Coordinates.lean#L126) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.raw_from_adapted`](Tier1/Coordinates.lean#L157) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.readout_synthesis`](Tier1/Readouts.lean#L44) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.adapted_from_raw`](Tier1/Readouts.lean#L51) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`map_baseFeature` (local)](Tier1/AdaptedEvaluation.lean#L10) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.map_baseMom`](Tier1/AdaptedEvaluation.lean#L14) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.evaluated_model_hankel`](Tier1/AdaptedEvaluation.lean#L22) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`tensorMonomial_prod` (local)](Tier1/TensorSymmetry.lean#L10) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.tensorMonomial_perm`](Tier1/TensorSymmetry.lean#L14) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.tensorMonomial_poseIndices`](Tier1/TensorSymmetry.lean#L18) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.dihedralEntry_perm`](Tier1/TensorSymmetry.lean#L25) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.dihedralEntry_poseIndices`](Tier1/TensorSymmetry.lean#L30) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.d4_entry_represented`](Tier1/TensorSymmetry.lean#L43) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.rank_ordered_d4_le`](Tier1/TensorSymmetry.lean#L53) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.pderiv_substitute`](Tier1/UpperCalculus.lean#L11) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.differentiated_relations`](Tier1/UpperCalculus.lean#L32) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.aeval_borderEquation`](Tier1/UpperCalculus.lean#L52) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`pderiv_inr_rename` (local)](Tier1/UpperCalculus.lean#L58) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.borderEquation_partial`](Tier1/UpperCalculus.lean#L65) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`map_momentH` (local)](Tier1/BorderPolynomials.lean#L28) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`map_momentB` (local)](Tier1/BorderPolynomials.lean#L35) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.aeval_hankelDet`](Tier1/BorderPolynomials.lean#L39) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.aeval_borderNumerator`](Tier1/BorderPolynomials.lean#L45) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.output_border_jacobian`](Tier1/BorderPolynomials.lean#L66) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.model_hankel_eq_gram`](Tier1/MomentRelations.lean#L22) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.model_border_eq_gram`](Tier1/MomentRelations.lean#L29) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.model_extra_eq_gram`](Tier1/MomentRelations.lean#L37) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`Tier1.moment_border_relations`](Tier1/MomentRelations.lean#L45) | [§10, Fourth-order rank defect (Gram matrix and bordered minors), L229–267](paper/discovery_report.md#L229) |
| [`audit_dc` (local)](Tier1/HankelWitness.lean#L13) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.model_hankel_at_auditPoint`](Tier1/HankelWitness.lean#L25) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.model_hankel_ne_zero`](Tier1/HankelWitness.lean#L44) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`regular_factorization` (local)](Tier1/RankTransfer.lean#L20) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.rank16_on_regular`](Tier1/RankTransfer.lean#L35) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.det17_polynomial_zero`](Tier1/RankTransfer.lean#L44) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.rank16_of_minor_vanishing`](Tier1/RankTransfer.lean#L66) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.observed_borderEquation_zero`](Tier1/RankUpperBound.lean#L18) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`differentiated_observed_relations` (local)](Tier1/RankUpperBound.lean#L24) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`raw_jacobian_from_adapted` (local)](Tier1/RankUpperBound.lean#L37) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.d4_rank_regular`](Tier1/RankUpperBound.lean#L46) | [§10, Theorem 1 (generic rank), L225–229](paper/discovery_report.md#L225) |
| [`Tier1.d4_all_maximal_minors_zero`](Tier1/RankUpperBound.lean#L54) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.d4_rank_everywhere`](Tier1/RankUpperBound.lean#L59) | [§10, Theorem 1 (generic rank), L225–229](paper/discovery_report.md#L225) |
| [`Tier1.ordered_d4_rank_everywhere`](Tier1/RankUpperBound.lean#L63) | [§10, Theorem 1 (generic rank), L225–229](paper/discovery_report.md#L225) |

### Five rank certificates

| Lean theorem | Report section and lines |
|---|---|
| [`Tier1.cert_inverse`](Tier1/Witness.lean#L203) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`jet_fst` (local)](Tier1/Jet.lean#L16) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.jet_snd`](Tier1/Jet.lean#L22) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.jacobianAt_eq_tangent`](Tier1/Jet.lean#L33) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.jacobianAt_ratCast`](Tier1/Jet.lean#L38) | [§10, Lower bounds from integer arithmetic (orbit basis, parameters, and ordering), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.audit_positive_normalized`](Tier1/AuditPoint.lean#L7) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`d4_alignment` (local)](Tier1/CertificateAlignment.lean#L19) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`d5_alignment` (local)](Tier1/CertificateAlignment.lean#L21) | [§10, Lower bounds from integer arithmetic (rational signals and probabilities), L271–275](paper/discovery_report.md#L271) |
| [`known_alignment` (local)](Tier1/CertificateAlignment.lean#L23) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`c4_alignment` (local)](Tier1/CertificateAlignment.lean#L25) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`fold_alignment` (local)](Tier1/CertificateAlignment.lean#L27) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.certificate_source`](Tier1/CertificateAlignment.lean#L32) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`det_int_cast` (local)](Tier1/MinorRank.lean#L12) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.integer_det_ne_zero`](Tier1/MinorRank.lean#L16) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.real_det_ne_zero`](Tier1/MinorRank.lean#L26) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.selected_rank_le`](Tier1/MinorRank.lean#L34) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`Tier1.certified_minor_rank`](Tier1/MinorRank.lean#L45) | [§10, Fourth-order rank comparison at a common rational point, L292–300](paper/discovery_report.md#L292) |
| [`update_fixedInput` (local)](Tier1/KnownWeights.lean#L24) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.knownCoordinate_hasDerivAt`](Tier1/KnownWeights.lean#L40) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`fixedMoment_sum` (local)](Tier1/KnownWeights.lean#L48) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`change_weight_column` (local)](Tier1/KnownWeights.lean#L58) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`auditSlice` (local)](Tier1/KnownWeights.lean#L95) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.known_rank_all_positive`](Tier1/KnownWeights.lean#L112) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.folded_means_eq`](Tier1/FoldRank.lean#L9) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.fold_first_moment_eq`](Tier1/FoldRank.lean#L14) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`rank_le_of_repeated_row` (local)](Tier1/FoldRank.lean#L23) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.fold_rank_everywhere`](Tier1/FoldRank.lean#L39) | [§12, Folded rank on the five-site grid, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.eval_minorPolynomial`](Tier1/RankLowerBounds.lean#L17) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.certified_determinants`](Tier1/RankLowerBounds.lean#L22) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.actual_minor_ne_zero`](Tier1/RankLowerBounds.lean#L26) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.certificate_source_real`](Tier1/RankLowerBounds.lean#L37) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.actual_real_minor_ne_zero`](Tier1/RankLowerBounds.lean#L48) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.known_positive_weights_rank`](Tier1/RankLowerBounds.lean#L54) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.rank_lower_at`](Tier1/RankLowerBounds.lean#L64) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.known_rank_lower_at`](Tier1/RankLowerBounds.lean#L70) | [§10, Lower bounds from integer arithmetic (fixed positive weights), L271–275](paper/discovery_report.md#L271) |
| [`Tier1.audit_in_rank_locus`](Tier1/RankLowerBounds.lean#L83) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.five_ranks_on_locus`](Tier1/RankLowerBounds.lean#L88) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.audit_real_in_rank_locus`](Tier1/RankLowerBounds.lean#L100) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |

### Branch and length-fifteen witnesses

| Lean theorem | Report section and lines |
|---|---|
| [`Tier1.normSq_mul_selector`](Tier1/Branches.lean#L29) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.conjugate_selector_difference`](Tier1/Branches.lean#L38) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`local_flip_difference` (local)](Tier1/Branches.lean#L51) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.cleared_branch_difference`](Tier1/Branches.lean#L62) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.branch_difference`](Tier1/Branches.lean#L83) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.eval_flipPolynomial`](Tier1/Branches.lean#L130) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`normSq_a` (local)](Tier1/Branches.lean#L148) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`normSq_b` (local)](Tier1/Branches.lean#L150) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`normSq_signed` (local)](Tier1/Branches.lean#L152) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.paper_unit_powers`](Tier1/Branches.lean#L155) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.paper_branch_cubics`](Tier1/Branches.lean#L160) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.paper_branch_lift`](Tier1/Branches.lean#L172) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`paper_cubic_im_pos` (local)](Tier1/Branches.lean#L179) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.branchWeights_normalized`](Tier1/Branches.lean#L182) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.paper_seven_numerators_positive`](Tier1/Branches.lean#L191) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.nonempty_flipPolynomial_ne_zero`](Tier1/Branches.lean#L204) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.nonempty_flip_count`](Tier1/Branches.lean#L211) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.paper_seven_mixture_differences`](Tier1/Branches.lean#L215) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.inverseFourier5_pos`](Tier1/Branches.lean#L229) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.paper_signals_positive`](Tier1/Branches.lean#L244) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.negativeRoot5_primitive`](Tier1/FourierMode.lean#L12) | [§10, Two candidate orbits for one component (Fourier analysis and cubic invariants), L304–308](paper/discovery_report.md#L304) |
| [`phase_add` (local)](Tier1/FourierReadout.lean#L13) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`phase_neg` (local)](Tier1/FourierReadout.lean#L19) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`fourier_shift` (local)](Tier1/FourierReadout.lean#L26) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`fourier_reflect` (local)](Tier1/FourierReadout.lean#L36) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`selector_shift` (local)](Tier1/FourierReadout.lean#L45) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.selector_view`](Tier1/FourierReadout.lean#L58) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`readout_pure` (local)](Tier1/FourierReadout.lean#L83) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.selector_from_measured`](Tier1/FourierReadout.lean#L101) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`inverse_root` (local)](Tier1/FourierInversion.lean#L11) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`positive_phase` (local)](Tier1/FourierInversion.lean#L16) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`inverse_sample` (local)](Tier1/FourierInversion.lean#L25) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`modeSum_eq` (local)](Tier1/FourierInversion.lean#L48) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`phase_product` (local)](Tier1/FourierInversion.lean#L58) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`inverse_mode` (local)](Tier1/FourierInversion.lean#L62) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.fourier_inverse_dc`](Tier1/FourierInversion.lean#L69) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.fourier_inverse_first`](Tier1/FourierInversion.lean#L73) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.fourier_inverse_second`](Tier1/FourierInversion.lean#L77) | [§10, A common witness for the seven conditions and positivity, L320](paper/discovery_report.md#L320) |
| [`Tier1.rationalTimeSignal_positive`](Tier1/RationalBranchPoint.lean#L17) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`Tier1.rationalTimeSignal_dc`](Tier1/RationalBranchPoint.lean#L19) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`fifth_sum` (local)](Tier1/RationalBranchPoint.lean#L24) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`time_mode` (local)](Tier1/RationalBranchPoint.lean#L30) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`cubic_difference_product` (local)](Tier1/RationalBranchPoint.lean#L39) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`not_real_of_difference` (local)](Tier1/RationalBranchPoint.lean#L77) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`Tier1.rational_time_seven_nonzero`](Tier1/RationalBranchPoint.lean#L84) | [§10, A common witness for the seven conditions (additional rational time-domain witness), L320](paper/discovery_report.md#L320) |
| [`Tier1.crtSignal_positive`](Tier1/L15Signals.lean#L23) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`scale_monomial` (local)](Tier1/L15Moments.lean#L12) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`crtMoment_eq_total` (local)](Tier1/L15Moments.lean#L20) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`crtMoment_posed` (local)](Tier1/L15Moments.lean#L31) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`crtMoment_permuted` (local)](Tier1/L15Moments.lean#L35) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`anchored_one` (local)](Tier1/L15Moments.lean#L42) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`anchored_two` (local)](Tier1/L15Moments.lean#L43) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`anchored_three` (local)](Tier1/L15Moments.lean#L44) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`anchored_four` (local)](Tier1/L15Moments.lean#L47) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`anchored_sorted` (local)](Tier1/L15Moments.lean#L51) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.crtMoments_through_four`](Tier1/L15Moments.lean#L63) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.crt_fifth_difference`](Tier1/L15Moments.lean#L85) | [§11, Odd-length full-spectrum counterexample (fifth-order difference), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.crt_centered_fifth_difference`](Tier1/L15Moments.lean#L91) | [§11, Fifth-order difference after subtracting the constant 2, L366–370](paper/discovery_report.md#L366) |
| [`crtSignal_eq_table` (local)](Tier1/L15SpectrumDistance.lean#L25) | [§11, Odd-length full-spectrum counterexample (full spectra of the physical signals), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.crt_bezout`](Tier1/L15SpectrumDistance.lean#L32) | [§11, Odd-length full-spectrum counterexample (full spectra of the physical signals), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.crt_full_spectrum`](Tier1/L15SpectrumDistance.lean#L39) | [§11, Odd-length full-spectrum counterexample (full spectra of the physical signals), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.crt_dft_ne_zero`](Tier1/L15SpectrumDistance.lean#L50) | [§11, Odd-length full-spectrum counterexample (full spectra of the physical signals), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.crt_pair_costs`](Tier1/L15SpectrumDistance.lean#L61) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`Tier1.crt_matchingDistSq`](Tier1/L15SpectrumDistance.lean#L67) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`Tier1.real_crt_positive`](Tier1/L15Real.lean#L17) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.cast_dihedralEntry`](Tier1/L15Real.lean#L22) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.realCrtMoment_cast`](Tier1/L15Real.lean#L28) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.real_crt_moments`](Tier1/L15Real.lean#L33) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.real_crt_gap`](Tier1/L15Real.lean#L37) | [§11, Odd-length full-spectrum counterexample (fifth-order difference), L366–370](paper/discovery_report.md#L366) |
| [`Tier1.real_crt_dft_ne_zero`](Tier1/L15Real.lean#L44) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`cast_finite_inf` (local)](Tier1/L15Real.lean#L49) | [§11, Odd-length full-spectrum counterexample (the L=15 construction and its first four orders), L366](paper/discovery_report.md#L366) |
| [`Tier1.cast_orbitDistSq`](Tier1/L15Real.lean#L53) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`Tier1.cast_matchingDistSq`](Tier1/L15Real.lean#L63) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`Tier1.real_crt_matchingDistSq`](Tier1/L15Real.lean#L72) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`Tier1.crt_inequivalent`](Tier1/BranchesAndL15.lean#L12) | [§11, Odd-length full-spectrum counterexample (optimal cross-matching), L370](paper/discovery_report.md#L370) |
| [`physical_readout` (local)](Tier1/BranchesAndL15.lean#L37) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.seven_measured_tensors_differ`](Tier1/BranchesAndL15.lean#L46) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |

### Main theorems

| Lean theorem | Report section and lines |
|---|---|
| [`Tier1.main_rank_defect`](Tier1/MainTheorem.lean#L16) | [§10, Fourth-order rank defect (change of basis, three independent constraints, and global vanishing), L267–269](paper/discovery_report.md#L267) |
| [`Tier1.main_five_ranks`](Tier1/MainTheorem.lean#L24) | [§10, Theorem 1 and minors for unknown and known weights, L227, L271–275](paper/discovery_report.md#L271), [§10, Comparison with shifts, L292–300](paper/discovery_report.md#L292), [§12, Folding, L412–420](paper/discovery_report.md#L412) |
| [`Tier1.main_branch_separation`](Tier1/MainTheorem.lean#L35) | [§10, A fourth-order mixture scalar rules out the seven other branches, L310–320](paper/discovery_report.md#L310) |
| [`Tier1.main_l15_ghost`](Tier1/MainTheorem.lean#L48) | [§11, Odd-length full-spectrum counterexample, L366–370](paper/discovery_report.md#L366) |

## Tier 1C moment preservation at each order in odd-length pMRA

Let `L = 2q+1`. The space `invariantSpace q d` consists of all real tensors invariant under permutations of the tensor slots, cyclic shifts, and reflections. The folded observation chooses the positive or negative index independently in each slot and sums the resulting `2^d` terms. All injectivity and nullity statements in the table take this entire invariant space as their domain. [Derivation and verification conventions](paper/structural_exploration.md#L142)

| Result | Lean declarations |
|---|---|
| The tensor pushforward identifies the dihedral group average with the shift-then-fold observation. | `fullMoment_group_average`, `fold_reflect`, `push_fullMoment`, `push_fullMixture`. [Time-domain definitions and proofs](Tier1C/PMRABridge.lean#L94) |
| The DC hyperplane for even Fourier test vectors characterizes the kernel of the time-domain pushforward. Through degree four, each multiset of absolute frequencies contributes at most one orbit of signed zero-sum tuples. | `push_zero_iff_cosine_hyperplane`, `signed_freq_unique`, `kernel_difference`. [Proof by duality and Fourier analysis](Tier1C/PMRABridge.lean#L598) |
| Cubic injectivity at every odd length `L ≥ 7` | `cubic_injective`. [Cubic elimination](Tier1C/PMRAOrder3And4.lean#L146) |
| Quartic injectivity at every odd length `L ≥ 27` and exact left inverses at the eight boundary lengths | `quartic_large_reduction`, `quartic_large_injective`, `quartic_boundary_reduction`. [Combinatorial elimination and finite certificates](Tier1C/PMRAOrder3And4.lean#L598) |
| Quartic injectivity at every odd length `L ≥ 11`. For mixtures with arbitrary real weights, the corresponding full and folded moment fibers agree, including comparisons between mixtures with different numbers of components. | `quartic_injective`, `cubic_mixture_fibers`, `quartic_mixture_fibers`. [Main results](Tier1C/PMRAOrder3And4.lean#L2297) |
| Among all odd lengths, quartic injectivity holds exactly when `11 ≤ 2q+1`. | `quartic_injective_iff`. [Sharp threshold](Tier1C/PMRAKernels.lean#L883) |

The [time-domain kernel and rank certificates](Tier1C/PMRAKernels.lean) use the same orbit ordering as the verification scripts. Each column records the common tensor value on one dihedral orbit of unordered indices. Exact summation over the rationals verifies that the image of each kernel vector vanishes on every ordered output. For each integer minor with rows indexed by ordered outputs, the proof checks modulo 101 that the square matrix times its proposed inverse equals the identity. This gives the rank lower bound over the reals.

| Odd length | Orbit count | Ordered outputs checked for each kernel vector | Quartic rank | Quartic nullity | Exact dimension and kernel basis |
|---:|---:|---:|---:|---:|---|
| 5 | 10 | 16 | 5 | 5 | `quartic_rank_nullity_5`, `quarticKernelBasis5` |
| 7 | 20 | 81 | 15 | 5 | `quartic_rank_nullity_7`, `quarticKernelBasis7` |
| 9 | 35 | 256 | 33 | 2 | `quartic_rank_nullity_9`, `quarticKernelBasis9` |

Run `lake build` to reproduce the checks. The three individual build logs cover the [time-domain bridge](verification/tier1c/01-bridge.log), [orders three and four](verification/tier1c/02-orders.log), and [kernels at small lengths](verification/tier1c/03-kernels.log). The [final project build](verification/tier1c/04-final-build.log) and the [axiom audit for each theorem](verification/tier1c/axioms.log) cover the combined entry point [Tier1C.lean](Tier1C.lean).

To recompute and compare the finite certificates independently, run the following commands in a Python environment with NumPy and SymPy installed. The [Python verification log](verification/tier1c/python-audit.log) records the orbit representatives and rational kernel bases.

```sh
python3 -B scripts/audit_fold_kernel.py --basis
python3 -B scripts/generate_pmra_boundary.py --check
python3 -B scripts/generate_pmra_charts.py --check
python3 -B scripts/generate_pmra_rank.py --check
lake env lean verification/PrintAxiomsTier1C.lean
```
