# Tier 1B theorems and manuscript sections

Section numbers in the tables refer to [structural_exploration.md](../../paper/structural_exploration.md). All dimensions and ranks refer to moments of orders one through four taken together.

All three modules built successfully in sequence. The logs give the full output for the [six-site model](01-d6.log), the [real fiber](02-real-fiber.log), the [bandlimit transfer](03-bandlimit.log), and the [final build and axiom list](04-final-build.log). The [audit script](../PrintAxiomsTier1B.lean) checks all 132 public theorems in `Tier1B` (125 original theorems plus the 7 continuous Haar and time-domain shift/reflection bridge theorems). Of these, all dependencies lie strictly in `propext`, `Classical.choice`, and `Quot.sound`.

## Four-component dihedral model on the full six-site signal space

The theorems in [this module](../../Tier1B/D6K4Rank.lean) belong to the `Tier1B.D6` namespace.

| Theorems | Manuscript section | Result proved in Lean |
| --- | --- | --- |
| `quartic_orbit_partition`, `quartic_word_covered`, `single_eq_orbitSize_mul_average` | §4, Theorem 2, and Appendix B | The 28 orbits cover every ordered index tuple through order four. Each orbit sum equals the orbit size times the original group-average moment. |
| `averagedMoment_coordinate_hasDerivAt`, `averageJacobianAt_rank` | §4, Theorem 2 | The Jacobian entries are the partial derivatives with respect to the 24 time-domain signal coordinates and 3 free weights. Normalization preserves rank. |
| `gramRead_three_add`, `gramRead_model`, `gram_rank_le_four`, `gramEquations_zero` | §4, Gram matrix proof of Theorem 2 | The 28 moments determine the Gram matrix of six features by a linear map. Adding the fourth component gives a rank-one update, and three bordered minors of size five vanish identically. |
| `generic_rank_le_25`, `rank_everywhere_le_25` | §4, Theorem 2 | The gradients of the three output constraints are generically linearly independent. The Jacobian has rank at most 25 over the fraction field and at every specialization. |
| `positive_witness`, `witnessCleared_source`, `witnessMinor_inverse`, `witnessMinor_det_ne_zero`, `witness_minor_ne_zero` | §4, row (6, 4) of the table, and Appendix B | All four weights equal 1/4. At the common positive rational witness, the integer matrix is four times the orbit-sum Jacobian. The selected submatrix of size 25 has an explicit right inverse modulo 101. |
| `generic_rank`, `averaged_rank_on_locus`, `averaged_real_witness_rank` | §4, Theorem 2, and §6, Summary of defects | The generic rank over the fraction field is 25. The group-averaged moments attain this rank on a nonempty principal open set and at the specified positive real witness. |

## Real fiber for two harmonics

The theorems in [this module](../../Tier1B/O2RealFiber.lean) belong to the `Tier1B.Fiber` namespace.

| Theorems | Manuscript section | Result proved in Lean |
| --- | --- | --- |
| `isolated_roots`, `roots_lt`, `support_factorization` | §2, A feasible real rectangle | Throughout the closed parameter interval, signs at six rational endpoints and the intermediate value theorem give three strictly separated roots and a factorization of the support cubic. |
| `feasible_bounds` | §2, A feasible real rectangle | For each root, four strict lower bounds control the weight, the two powers, and the discriminant margin throughout the rectangle, including its boundary. |
| `centered_power_moments`, `weights_sum`, `coeff_moments_constant` | §2, Two free parameters of the generic fiber | Lagrange interpolation and the recurrence for the support polynomial fix the power sums of degrees 0 through 4 and all 15 mixture moments. |
| `real_signal_lift`, `atom_readouts`, `rotation_invariant`, `reflection_invariant` | §1, Model, and §2, A feasible real rectangle | Explicit square roots give complex harmonic coefficients realizing the two powers and the real part of the bispectrum. These coordinates are invariant under rotations and reflections. |
| `fourier_readout`, `all_ordered_readouts`, `ordered_moment_constant`, `o2_haar_word_eq`, `o2_haar_moment_constant`, `real_two_parameter_fiber` | §2, Fourth-order fiber for two harmonics | Every ordered Fourier word of orders one through four with zero total frequency reduces to one of these 15 real coordinates, and `o2_haar_word_eq` / `o2_haar_moment_constant` establish constancy of the continuous $O(2)$ Haar mixture integrals on the closed rectangle for all ordered words of degree 1–4. |
| `support_coefficient_readback`, `phase_coefficient_readback`, `faithful_parameters`, `physical_parameters_faithful` | §2, Two free parameters of the generic fiber | The quadratic coefficients of the support polynomial and phase interpolant recover $u$ and $v$, respectively. The parameterization remains injective after component labels are forgotten. |
| `node_displacement`, `continuous_physical_parameters` | §2, A feasible real rectangle | Corresponding roots satisfy a Lipschitz bound on the entire interval. Each component’s weight, DC term, and two complex coefficients vary continuously on the whole closed rectangle. |

## Bandlimit transfer for three harmonics and the rank jump at length 12

The theorems in [this module](../../Tier1B/BandlimitTransfer.lean) belong to the `Tier1B.Band` namespace.

| Theorems | Manuscript section | Result proved in Lean |
| --- | --- | --- |
| `no_alias`, `no_alias_vector`, `coordinate_transfer`, `discrete_coordinate_tables` | §3, No-aliasing transfer lemma | For $L>dM$, a sum of at most $d$ integer frequencies, each of absolute value at most $M$, vanishes modulo $L$ exactly when it vanishes in the integers. With $M=3$ and $d=4$, this transfers all 25 real-part coordinates or all 31 real rotation-invariant coordinates, row by row. |
| `wordVal_complex`, `rotated_word`, `reflected_word_components`, `discrete_word_invariant_iff`, `continuous_word_invariant_iff` | §1, Model, and §3, Frequency selection | The total frequency gives the rotation character of each harmonic monomial of a real signal. Reflection conjugates all factors simultaneously. |
| `cyclic_mean`, `circle_mean`, `bandlimited_average_transfer`, `dihedral_average_transfer`, `sampled_dihedral_average_transfer` | §3, No-aliasing transfer lemma | The normalized sum over the finite rotation group equals the integral over the unit circle with respect to Haar probability measure. Including reflections takes the real part of this common average, and `sampled_dihedral_average_transfer` links time-domain shifts/reflections directly to continuous $O(2)$ Haar averaging. |
| `sampledCoefficient_recovers`, `sampleFourier_injective`, `sampleFourier_shift`, `sampleFourier_reflect`, `sampledCoefficient_shift`, `sampledCoefficient_reflect` | §3, Bandlimited subspace | For every $L>6$, discrete Fourier sums recover all seven parameters from the real time-domain samples and intertwine time-domain shifts and reflections with `rotatedSpectrum` and complex conjugation. |
| `witnessCleared_source`, `sliceJacobianAt_eq`, `sliceMoment_coordinate_hasDerivAt`, `sliceWitness_positive_first_modes` | §3 and Appendix A | The three real signals and two free weights give 23 partial derivatives. Multiplication by six clears the denominators. The slice sets the three imaginary parts of the first harmonics to zero, giving a composite map in 20 real variables. |
| `gramEquations_zero`, `generic_o_rank_le`, `generic_boundary_rank_le`, `so2_full_rank_le` | §2, Phase-independent coordinates, and §3, Boundary case | Six independent bordered Gram constraints bound the dihedral ranks by 19 and 20, respectively. Three independent rotation tangent vectors bound the rank of the continuous rotation model by 20. |
| `o2_certificate`, `so2Slice_certificate`, `so2_certificate`, `d12_certificate`, `d12Slice_certificate` | §3, Rank table, and Appendix A | The specified minors are nonzero both at the real witness and over the rational function field. The full SO(2) model and its slice share the same minor of size 20. |
| `bandlimited_ranks`, `boundary_jump_words`, `boundary_moment_real_fourth`, `boundary_jump`, `boundary_real_witness_ranks` | §3, The boundary at $L=12$ | For all $L≥13$, the dihedral and cyclic models have ranks 19 and 20, respectively. At $L=12$, the expectation of the real part of the fourth power of the third harmonic provides an additional coordinate. The rank reaches 20 in both the full and fixed-phase models. |

### Integer normalization of the witness minors

Python computes the residues below by elimination on the selected minors modulo 101. Lean checks how the denominators were cleared and verifies the right-inverse identity, then transfers nonvanishing of the determinant to characteristic zero. The manuscript uses modulus 1000003 and a different column scaling, so the residues in the two tables depend on their respective conventions.

| Model | Matrix after clearing denominators | Minor size | Residue modulo 101 |
| --- | --- | ---: | ---: |
| Six-site D₆, four components | 4 times the orbit-sum Jacobian | 25 | 79 |
| O(2), three harmonics | 6 times the Jacobian | 19 | 28 |
| SO(2), three harmonics with fixed phases | 6 times the slice Jacobian | 20 | 32 |
| D₁₂, three harmonics on the full space | 6 times the Jacobian | 20 | 92 |
| D₁₂, three harmonics with fixed phases | 6 times the slice Jacobian | 20 | 65 |

## Index of all named theorems

Private theorems are listed under the namespace and name used in their source file. Each line link points to the first line of the declaration.

### D6K4Rank

| Theorem declaration | Visibility | Manuscript section |
| --- | --- | --- |
| [Tier1B.D6.map_single](../../Tier1B/D6K4Rank.lean#L73) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.map_moment](../../Tier1B/D6K4Rank.lean#L78) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.aeval_polys](../../Tier1B/D6K4Rank.lean#L86) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.moment_coordinate_hasDerivAt](../../Tier1B/D6K4Rank.lean#L90) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.positive_witness](../../Tier1B/D6K4Rank.lean#L99) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.jet_fst](../../Tier1B/D6K4Rank.lean#L104) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.jet_snd](../../Tier1B/D6K4Rank.lean#L108) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.jacobian_eq_jet](../../Tier1B/D6K4Rank.lean#L119) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.cast_signalJet](../../Tier1B/D6K4Rank.lean#L142) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.cast_weightJet](../../Tier1B/D6K4Rank.lean#L147) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.witnessCleared_source](../../Tier1B/D6K4Rank.lean#L151) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.orbit_multiplicities](../../Tier1B/D6K4Rank.lean#L177) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.word_tensor](../../Tier1B/D6K4Rank.lean#L182) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.movedWord_value](../../Tier1B/D6K4Rank.lean#L188) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.pose_sum](../../Tier1B/D6K4Rank.lean#L196) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.single_eq_orbitSize_mul_average](../../Tier1B/D6K4Rank.lean#L209) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.mem_sortedWords](../../Tier1B/D6K4Rank.lean#L229) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.quartic_orbit_partition](../../Tier1B/D6K4Rank.lean#L247) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.quartic_word_covered](../../Tier1B/D6K4Rank.lean#L253) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.moment_eq_length_mul_averaged](../../Tier1B/D6K4Rank.lean#L279) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.polys_eq_scale](../../Tier1B/D6K4Rank.lean#L289) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.aeval_averagedPolys](../../Tier1B/D6K4Rank.lean#L293) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.averagedMoment_coordinate_hasDerivAt](../../Tier1B/D6K4Rank.lean#L303) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.averageJacobianAt_rank](../../Tier1B/D6K4Rank.lean#L309) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.map_gramRead](../../Tier1B/D6K4Rank.lean#L346) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gramRead_single](../../Tier1B/D6K4Rank.lean#L361) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gramRead_average](../../Tier1B/D6K4Rank.lean#L371) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gramRead_three_add](../../Tier1B/D6K4Rank.lean#L379) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gramRead_model](../../Tier1B/D6K4Rank.lean#L394) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gram_rank_le_four](../../Tier1B/D6K4Rank.lean#L405) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.minor_residues](../../Tier1B/D6K4Rank.lean#L481) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_0](../../Tier1B/D6K4Rank.lean#L486) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_1](../../Tier1B/D6K4Rank.lean#L491) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_2](../../Tier1B/D6K4Rank.lean#L496) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_3](../../Tier1B/D6K4Rank.lean#L501) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_4](../../Tier1B/D6K4Rank.lean#L506) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_5](../../Tier1B/D6K4Rank.lean#L511) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_6](../../Tier1B/D6K4Rank.lean#L516) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_7](../../Tier1B/D6K4Rank.lean#L521) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_8](../../Tier1B/D6K4Rank.lean#L526) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_9](../../Tier1B/D6K4Rank.lean#L531) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_10](../../Tier1B/D6K4Rank.lean#L536) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_11](../../Tier1B/D6K4Rank.lean#L541) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_12](../../Tier1B/D6K4Rank.lean#L546) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_13](../../Tier1B/D6K4Rank.lean#L551) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_14](../../Tier1B/D6K4Rank.lean#L556) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_15](../../Tier1B/D6K4Rank.lean#L561) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_16](../../Tier1B/D6K4Rank.lean#L566) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_17](../../Tier1B/D6K4Rank.lean#L571) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_18](../../Tier1B/D6K4Rank.lean#L576) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_19](../../Tier1B/D6K4Rank.lean#L581) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_20](../../Tier1B/D6K4Rank.lean#L586) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_21](../../Tier1B/D6K4Rank.lean#L591) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_22](../../Tier1B/D6K4Rank.lean#L596) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_23](../../Tier1B/D6K4Rank.lean#L601) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.inverse_row_24](../../Tier1B/D6K4Rank.lean#L606) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.witnessMinor_inverse](../../Tier1B/D6K4Rank.lean#L611) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.witnessMinor_det_ne_zero](../../Tier1B/D6K4Rank.lean#L645) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_ge_25_of_alignment](../../Tier1B/D6K4Rank.lean#L649) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.eval_minorPolynomial](../../Tier1B/D6K4Rank.lean#L674) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.witness_minor_ne_zero](../../Tier1B/D6K4Rank.lean#L678) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_ge_of_selected_det](../../Tier1B/D6K4Rank.lean#L690) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_ge_25_on_locus](../../Tier1B/D6K4Rank.lean#L696) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.real_witness_minor_ne_zero](../../Tier1B/D6K4Rank.lean#L700) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.real_witness_rank_ge_25](../../Tier1B/D6K4Rank.lean#L707) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.generic_rank_ge_25](../../Tier1B/D6K4Rank.lean#L711) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.detSmall_eq](../../Tier1B/D6K4Rank.lean#L734) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.outputJet_snd](../../Tier1B/D6K4Rank.lean#L743) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.fiveThroughFour](../../Tier1B/D6K4Rank.lean#L755) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gram_minor_four](../../Tier1B/D6K4Rank.lean#L764) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.eval_gramEquation](../../Tier1B/D6K4Rank.lean#L778) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.probe_output](../../Tier1B/D6K4Rank.lean#L796) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.small_border_tangent](../../Tier1B/D6K4Rank.lean#L801) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.map_normals_probe](../../Tier1B/D6K4Rank.lean#L810) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.normal_det_ne_zero](../../Tier1B/D6K4Rank.lean#L818) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.normals_mul](../../Tier1B/D6K4Rank.lean#L829) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.generic_rank_le](../../Tier1B/D6K4Rank.lean#L836) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.exists_rank_minor](../../Tier1B/D6K4Rank.lean#L853) | Private | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_specialization_le](../../Tier1B/D6K4Rank.lean#L882) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.gramEquations_zero](../../Tier1B/D6K4Rank.lean#L901) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.generic_rank_le_25](../../Tier1B/D6K4Rank.lean#L906) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_everywhere_le_25](../../Tier1B/D6K4Rank.lean#L910) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.generic_rank](../../Tier1B/D6K4Rank.lean#L920) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.rank_on_locus](../../Tier1B/D6K4Rank.lean#L923) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.real_witness_rank](../../Tier1B/D6K4Rank.lean#L927) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.averaged_rank_on_locus](../../Tier1B/D6K4Rank.lean#L931) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |
| [Tier1B.D6.averaged_real_witness_rank](../../Tier1B/D6K4Rank.lean#L936) | Public | [§4, Fourth-order defects and third-order capacity on the full discrete space](../../paper/structural_exploration.md#L100) |

### O2RealFiber

| Theorem declaration | Visibility | Manuscript section |
| --- | --- | --- |
| [Tier1B.Fiber.open_root_of_ivt](../../Tier1B/O2RealFiber.lean#L45) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.isolated_roots](../../Tier1B/O2RealFiber.lean#L53) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.roots_lt](../../Tier1B/O2RealFiber.lean#L68) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.quadratic_unique](../../Tier1B/O2RealFiber.lean#L72) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.support_coefficients](../../Tier1B/O2RealFiber.lean#L84) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.support_factorization](../../Tier1B/O2RealFiber.lean#L99) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.product_abs_bound](../../Tier1B/O2RealFiber.lean#L109) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.all_weight_bounds](../../Tier1B/O2RealFiber.lean#L115) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.phase_term_bounds](../../Tier1B/O2RealFiber.lean#L144) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.slack_from_bounds](../../Tier1B/O2RealFiber.lean#L153) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.feasible_bounds](../../Tier1B/O2RealFiber.lean#L161) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.lagrange_exact](../../Tier1B/O2RealFiber.lean#L207) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.centered_power_moments](../../Tier1B/O2RealFiber.lean#L224) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.weights_sum](../../Tier1B/O2RealFiber.lean#L258) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.coeff_moments_constant](../../Tier1B/O2RealFiber.lean#L268) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.rotation_invariant](../../Tier1B/O2RealFiber.lean#L308) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.reflection_invariant](../../Tier1B/O2RealFiber.lean#L320) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.real_signal_lift](../../Tier1B/O2RealFiber.lean#L330) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.fourier_readout](../../Tier1B/O2RealFiber.lean#L368) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.in_words](../../Tier1B/O2RealFiber.lean#L378) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.word_table](../../Tier1B/O2RealFiber.lean#L388) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.fourier_complete](../../Tier1B/O2RealFiber.lean#L395) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.mode_reversed](../../Tier1B/O2RealFiber.lean#L411) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.wordEntry_conjugate](../../Tier1B/O2RealFiber.lean#L415) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.wordEntry_sorted](../../Tier1B/O2RealFiber.lean#L421) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.wordEntry_canonical](../../Tier1B/O2RealFiber.lean#L425) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.all_ordered_readouts](../../Tier1B/O2RealFiber.lean#L433) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.support_coefficient_readback](../../Tier1B/O2RealFiber.lean#L448) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.phase_coefficient_readback](../../Tier1B/O2RealFiber.lean#L454) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.root_at_node](../../Tier1B/O2RealFiber.lean#L466) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.faithful_parameters](../../Tier1B/O2RealFiber.lean#L474) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.atom_readouts](../../Tier1B/O2RealFiber.lean#L512) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.physical_moments](../../Tier1B/O2RealFiber.lean#L521) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.invariantSupport_mixture](../../Tier1B/O2RealFiber.lean#L540) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.physical_parameters_faithful](../../Tier1B/O2RealFiber.lean#L556) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.real_two_parameter_fiber](../../Tier1B/O2RealFiber.lean#L565) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.ordered_moment_constant](../../Tier1B/O2RealFiber.lean#L573) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.o2_haar_word_eq](../../Tier1B/O2RealFiber.lean#L602) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.o2_haar_moment_constant](../../Tier1B/O2RealFiber.lean#L617) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.factor_displacement](../../Tier1B/O2RealFiber.lean#L586) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.node_displacement](../../Tier1B/O2RealFiber.lean#L593) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.continuous_node](../../Tier1B/O2RealFiber.lean#L625) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.continuous_weights](../../Tier1B/O2RealFiber.lean#L634) | Private | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |
| [Tier1B.Fiber.continuous_physical_parameters](../../Tier1B/O2RealFiber.lean#L647) | Public | [§2, General results for continuous groups and a two-dimensional fiber](../../paper/structural_exploration.md#L20) |

### BandlimitTransfer

| Theorem declaration | Visibility | Manuscript section |
| --- | --- | --- |
| [Tier1B.Band.wordVal_complex](../../Tier1B/BandlimitTransfer.lean#L48) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_mode](../../Tier1B/BandlimitTransfer.lean#L73) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_word](../../Tier1B/BandlimitTransfer.lean#L78) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_single](../../Tier1B/BandlimitTransfer.lean#L85) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_moment](../../Tier1B/BandlimitTransfer.lean#L91) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.aeval_polys](../../Tier1B/BandlimitTransfer.lean#L99) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.moment_coordinate_hasDerivAt](../../Tier1B/BandlimitTransfer.lean#L103) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.witness_positive_weights](../../Tier1B/BandlimitTransfer.lean#L114) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.jet_fst](../../Tier1B/BandlimitTransfer.lean#L117) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.jet_snd](../../Tier1B/BandlimitTransfer.lean#L121) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.jacobian_eq_jet](../../Tier1B/BandlimitTransfer.lean#L132) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.cast_signalJet](../../Tier1B/BandlimitTransfer.lean#L154) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.cast_weightJet](../../Tier1B/BandlimitTransfer.lean#L159) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.witnessCleared_source](../../Tier1B/BandlimitTransfer.lean#L163) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceEmbed_gauge](../../Tier1B/BandlimitTransfer.lean#L195) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceEmbed_witness](../../Tier1B/BandlimitTransfer.lean#L199) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceWitness_positive_first_modes](../../Tier1B/BandlimitTransfer.lean#L203) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.eval_slice_embed](../../Tier1B/BandlimitTransfer.lean#L219) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.aeval_slicePolys](../../Tier1B/BandlimitTransfer.lean#L224) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceMoment_coordinate_hasDerivAt](../../Tier1B/BandlimitTransfer.lean#L229) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceIndex_iff](../../Tier1B/BandlimitTransfer.lean#L236) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.slice_pderiv](../../Tier1B/BandlimitTransfer.lean#L241) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sliceJacobianAt_eq](../../Tier1B/BandlimitTransfer.lean#L253) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.list_sum_abs_bound](../../Tier1B/BandlimitTransfer.lean#L335) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.no_alias](../../Tier1B/BandlimitTransfer.lean#L346) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.no_alias_vector](../../Tier1B/BandlimitTransfer.lean#L356) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.mem_frequencyWords](../../Tier1B/BandlimitTransfer.lean#L368) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.coordinate_transfer](../../Tier1B/BandlimitTransfer.lean#L396) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.o2_coordinate_table](../../Tier1B/BandlimitTransfer.lean#L407) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_coordinate_table](../../Tier1B/BandlimitTransfer.lean#L408) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_coordinate_table](../../Tier1B/BandlimitTransfer.lean#L409) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.discrete_coordinate_tables](../../Tier1B/BandlimitTransfer.lean#L411) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_jump_words](../../Tier1B/BandlimitTransfer.lean#L417) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.alias_real_fourth](../../Tier1B/BandlimitTransfer.lean#L428) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_moment_real_fourth](../../Tier1B/BandlimitTransfer.lean#L438) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spectralWord_physical](../../Tier1B/BandlimitTransfer.lean#L454) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.rotated_word](../../Tier1B/BandlimitTransfer.lean#L458) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.reflected_word](../../Tier1B/BandlimitTransfer.lean#L469) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.reflected_word_components](../../Tier1B/BandlimitTransfer.lean#L473) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.testWord_one](../../Tier1B/BandlimitTransfer.lean#L480) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.invariant_iff](../../Tier1B/BandlimitTransfer.lean#L492) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.primitive_character](../../Tier1B/BandlimitTransfer.lean#L501) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.discrete_word_invariant_iff](../../Tier1B/BandlimitTransfer.lean#L507) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.continuous_word_invariant_iff](../../Tier1B/BandlimitTransfer.lean#L516) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.real_spectrum_symmetry](../../Tier1B/BandlimitTransfer.lean#L538) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.rotated_spectrum_symmetry](../../Tier1B/BandlimitTransfer.lean#L543) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.cyclic_mean](../../Tier1B/BandlimitTransfer.lean#L555) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampleFourier_cast](../../Tier1B/BandlimitTransfer.lean#L584) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampled_orthogonality](../../Tier1B/BandlimitTransfer.lean#L603) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampledCoefficient_recovers](../../Tier1B/BandlimitTransfer.lean#L633) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampleFourier_injective](../../Tier1B/BandlimitTransfer.lean#L648) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.circle_mean](../../Tier1B/BandlimitTransfer.lean#L676) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.bandlimited_average_transfer](../../Tier1B/BandlimitTransfer.lean#L710) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.reflection_average](../../Tier1B/BandlimitTransfer.lean#L719) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.dihedral_average_transfer](../../Tier1B/BandlimitTransfer.lean#L723) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampleFourier_shift](../../Tier1B/BandlimitTransfer.lean#L779) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampleFourier_reflect](../../Tier1B/BandlimitTransfer.lean#L787) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampledCoefficient_shift](../../Tier1B/BandlimitTransfer.lean#L795) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampledCoefficient_reflect](../../Tier1B/BandlimitTransfer.lean#L805) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.sampled_dihedral_average_transfer](../../Tier1B/BandlimitTransfer.lean#L915) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_readGram](../../Tier1B/BandlimitTransfer.lean#L750) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.readGram_average](../../Tier1B/BandlimitTransfer.lean#L755) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.readGram_single](../../Tier1B/BandlimitTransfer.lean#L760) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.readGram_model](../../Tier1B/BandlimitTransfer.lean#L765) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.detSmall_eq](../../Tier1B/BandlimitTransfer.lean#L780) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.outputJet_snd](../../Tier1B/BandlimitTransfer.lean#L789) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.eval_gramEquation](../../Tier1B/BandlimitTransfer.lean#L812) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.probe_output](../../Tier1B/BandlimitTransfer.lean#L830) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.small_border_tangent](../../Tier1B/BandlimitTransfer.lean#L835) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.map_normals_probe](../../Tier1B/BandlimitTransfer.lean#L844) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.normal_det_ne_zero](../../Tier1B/BandlimitTransfer.lean#L852) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.gramEquations_zero](../../Tier1B/BandlimitTransfer.lean#L864) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.normals_mul_o](../../Tier1B/BandlimitTransfer.lean#L869) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.normalK_minor](../../Tier1B/BandlimitTransfer.lean#L879) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.normalK_full](../../Tier1B/BandlimitTransfer.lean#L885) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.normalK_annihilates](../../Tier1B/BandlimitTransfer.lean#L889) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.generic_o_rank_le](../../Tier1B/BandlimitTransfer.lean#L894) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_prefix](../../Tier1B/BandlimitTransfer.lean#L900) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.generic_boundary_rank_le](../../Tier1B/BandlimitTransfer.lean#L903) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.o_rank_everywhere](../../Tier1B/BandlimitTransfer.lean#L924) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_rank_everywhere](../../Tier1B/BandlimitTransfer.lean#L928) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spin_apply](../../Tier1B/BandlimitTransfer.lean#L948) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spin_weight](../../Tier1B/BandlimitTransfer.lean#L963) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spin_mode](../../Tier1B/BandlimitTransfer.lean#L966) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spin_word](../../Tier1B/BandlimitTransfer.lean#L975) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so_word_character](../../Tier1B/BandlimitTransfer.lean#L989) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.spin_single](../../Tier1B/BandlimitTransfer.lean#L993) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_kernel](../../Tier1B/BandlimitTransfer.lean#L1004) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_full_rank_le](../../Tier1B/BandlimitTransfer.lean#L1014) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.selected_det_rank](../../Tier1B/BandlimitTransfer.lean#L1046) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.MinorWitness.real_rank](../../Tier1B/BandlimitTransfer.lean#L1056) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.MinorWitness.generic_rank](../../Tier1B/BandlimitTransfer.lean#L1059) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.certify_polynomial_minor](../../Tier1B/BandlimitTransfer.lean#L1063) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.MinorWitness.exact_on_locus](../../Tier1B/BandlimitTransfer.lean#L1099) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.o2ModularInverse](../../Tier1B/BandlimitTransfer.lean#L1165) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2SliceModularInverse](../../Tier1B/BandlimitTransfer.lean#L1229) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.d12ModularInverse](../../Tier1B/BandlimitTransfer.lean#L1293) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.d12SliceModularInverse](../../Tier1B/BandlimitTransfer.lean#L1357) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.full_selection_source](../../Tier1B/BandlimitTransfer.lean#L1368) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.slice_selection_source](../../Tier1B/BandlimitTransfer.lean#L1374) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.o2_certificate](../../Tier1B/BandlimitTransfer.lean#L1382) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2Slice_certificate](../../Tier1B/BandlimitTransfer.lean#L1388) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.d12_certificate](../../Tier1B/BandlimitTransfer.lean#L1394) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.d12Slice_certificate](../../Tier1B/BandlimitTransfer.lean#L1400) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_certificate](../../Tier1B/BandlimitTransfer.lean#L1406) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.rank_from_list](../../Tier1B/BandlimitTransfer.lean#L1417) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.generic_rank_list](../../Tier1B/BandlimitTransfer.lean#L1435) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.slice_rank_list](../../Tier1B/BandlimitTransfer.lean#L1440) | Private | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.o2_generic_rank](../../Tier1B/BandlimitTransfer.lean#L1449) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_generic_rank](../../Tier1B/BandlimitTransfer.lean#L1452) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.so2_slice_full_rank](../../Tier1B/BandlimitTransfer.lean#L1455) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_full_rank](../../Tier1B/BandlimitTransfer.lean#L1458) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_slice_full_rank](../../Tier1B/BandlimitTransfer.lean#L1461) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.bandlimited_ranks](../../Tier1B/BandlimitTransfer.lean#L1466) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_jump](../../Tier1B/BandlimitTransfer.lean#L1475) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
| [Tier1B.Band.boundary_real_witness_ranks](../../Tier1B/BandlimitTransfer.lean#L1483) | Public | [§3, Consequences of the continuous results at infinitely many sampling lengths](../../paper/structural_exploration.md#L82) |
