# Spatial scale space from hemigroup axioms: computing image pyramids in the plane — release computation-v0.1

This repository is the verification artifact of the article of the same name (the PDF is at the
root). It is an export of the development repository at revision `d9e9201`, restricted to
what the article's statements rest on; the development repository also holds the material of
other modules of the same theory and stays private until they are released.

## What is here

- `Formalization/` — the Lean 4 development: the transitive import closure of every module that a
  numbered statement of the article names (167 modules), with the toolchain pinned
  in-tree (`lean-toolchain`, `lake-manifest.json`).
- `Formalization/CIAxiomGuard.lean` — prints the axiom usage of every named declaration.
- `blueprint/trust-boundary.txt`, `blueprint/AXIOMS.md` — the 14 interface names of
  the full development, each with the page-verified citation it rests on and the step it carries
  beyond its source; `blueprint/AXIOMS-verbatim.md`, where it is present, sets the sources' own
  wording beside each entry. Section 1.1 of the paper says which of them the article's theorems rest on.
- `blueprint/src/parts/` — the statements and proofs of record of the blueprint's chapters 6–8, with the `\lean{}` tag naming the declaration
  behind each statement; a chapter of another module is included where the article transcribes a
  statement from it.
- `paper/`, `figures/` — the article's sources.
- `notes/` — the process account, the external reviews verbatim, and the response plan.
- `scripts/reproduce.py`, `scripts/image_experiments.py`, `scripts/image_run.py`, `scripts/make_figure.py`, `scripts/measure_costs.py`, `scripts/make_figures_computation.py`, `scripts/ring_quadrature.py`, `scripts/stencil_lib.py`, `scripts/stencil_nine_point.py`, `scripts/stencil_pyramid_levels.py`, `scripts/stencil_subsampling.py`, `scripts/fetch_images.py`, `scripts/paper_b_declarations_table.py`, `scripts/planepyr`, `scripts/data`, `scripts/tests`, `records/pyramids/MEASURED.md`, `records/pyramids/check-hessian-roughness.py`, `records/pyramids/check-nyquist-mixed.py` — the files that the article names by these paths.

## Verifying

    cd Formalization
    lake exe cache get        # Mathlib's prebuilt oleans
    lake build
    lake env lean CIAxiomGuard.lean

The last command prints, for `Pyramids.no_first_order_cascade_1`, the axioms it rests on: Lean's three
logical axioms and the interface names section 1.1 of the paper lists.

## Statements and declarations

| blueprint node (chapter) | declarations |
|---|---|
| `prop:nine-point-family-levy (06)` | `Pyramids.nine_point_family_levy_walk`, `Pyramids.nine_point_family_levy_compound` |
| `prop:nine-point-family-rotation (06)` | `Pyramids.nine_point_family_rotation` |
| `def:nine-point-stencil (06)` | `Pyramids.nineBox`, `Pyramids.nineStencilOp`, `Pyramids.nineStencilSymbol`, `Pyramids.IsConsistentStencil`, `Pyramids.IsSignedPermInvariantStencil` |
| `prop:nine-point-family-unique (06)` | `Pyramids.nine_point_family_unique_char`, `Pyramids.nine_point_family_unique_expansion`, `Pyramids.nine_point_family_unique_isotropic`, `Pyramids.nine_point_family_unique_gap` |
| `prop:nine-point-family-kernel (06)` | `Pyramids.nine_point_family_kernel` |
| `prop:nine-point-family-sharp (06)` | `Pyramids.nine_point_family_sharp` |
| `def:neighbourhood-principle (06)` | `Pyramids.HasGridImplicitEulerPrinciple`, `Pyramids.IsSignedKernel`, `Pyramids.axisNbrs`, `Pyramids.nbrs8` |
| `prop:grid-implicit-euler-principle (06)` | `Pyramids.grid_implicit_euler_principle` |
| `prop:grid-implicit-euler-principle-five (06)` | `Pyramids.grid_implicit_euler_principle_five`, `Pyramids.grid_implicit_euler_principle_five_iff` |
| `prop:grid-implicit-euler-principle-nine (06)` | `Pyramids.grid_implicit_euler_principle_nine`, `Pyramids.grid_implicit_euler_principle_nine_iff` |
| `prop:grid-implicit-euler-principle-nine-axis (06)` | `Pyramids.grid_implicit_euler_principle_nine_axis` |
| `prop:grid-implicit-euler-principle-frame (06)` | `Pyramids.grid_implicit_euler_principle_frame` |
| `lem:mehrstellen-splitting (06)` | `Pyramids.mehrstellen_splitting` |
| `prop:full-mehrstellen (06)` | `Pyramids.full_mehrstellen_1`, `Pyramids.full_mehrstellen_2`, `Pyramids.full_mehrstellen_3` |
| `prop:positivity-threshold (06)` | `Pyramids.positivity_threshold` |
| `prop:positivity-threshold-onset (06)` | `Pyramids.positivity_threshold_onset` |
| `prop:full-mehrstellen-cascade (06)` | `Pyramids.full_mehrstellen_cascade`, `Pyramids.full_mehrstellen_cascade_on`, `Pyramids.IsGridCascadeOn`, `Pyramids.full_mehrstellen_cascade_invariance`, `Pyramids.full_mehrstellen_cascade_below` |
| `prop:full-mehrstellen-no-principle (06)` | `Pyramids.full_mehrstellen_no_principle` |
| `prop:helmholtz-subsampling (06)` | `Pyramids.subsampling_line_index_one`, `Pyramids.subsampling_sampled_laplace`, `Pyramids.subsampling_line_not_exact`, `Pyramids.subsampling_not_exact`, `Pyramids.subsampling_products`, `Pyramids.IsExactSubsample`, `Pyramids.isExactSubsample_line_index_one`, `Pyramids.isExactSubsample_iff_isExactSubsampleIn`, `Pyramids.subsampling_nine_point_not_exact`, `Pyramids.IsExactSubsampleNine` |
| `lem:exact-ladder-powers (06)` | `Pyramids.exact_ladder_powers`, `Pyramids.isLatticeMask_convPow`, `Pyramids.carriesLatticeLadder_convPow`, `Pyramids.exact_ladder_convPow` |
| `prop:frame-pyramid-index (06)` | `Pyramids.frame_pyramid_index` |
| `cor:no-first-order-cascade (07)` | `Pyramids.no_first_order_cascade_1`, `Pyramids.no_first_order_cascade_2`, `Pyramids.no_first_order_cascade_2_quotient` |
| `lem:rotation-invariant-product (07)` | `Pyramids.rotation_invariant_product` |
| `lem:rotation-invariant-image (07)` | `Pyramids.rotation_invariant_image`, `Pyramids.rotation_invariant_image_converse` |
| `prop:separable-frame (07)` | `Pyramids.separable_frame_matern`, `Pyramids.separable_frame_gaussian`, `Pyramids.separable_frame_no_frame`, `Pyramids.separable_frame_diag_iff`, `Pyramids.separable_frame_converse`, `Pyramids.convd_push_eq_dilFun`, `Pyramids.convd_push_integrable_iff` |
| `def:subsampling-setting (07)` | `Pyramids.stencilSymbol`, `Pyramids.subsTildeD`, `Pyramids.phaseBox`, `Pyramids.subsC2`, `Pyramids.stencilKernel`, `Pyramids.subsTransfer`, `Pyramids.subsample`, `Pyramids.renormSubsample`, `Pyramids.subsS`, `Pyramids.subsSPow`, `Pyramids.coarseMember`, `Pyramids.kernelTV`, `Pyramids.aliasReps`, `Pyramids.aliasPt`, `Pyramids.subsY0`, `Pyramids.subsYq`, `Pyramids.norm_gridFourier_sub_le_kernelTV` |
| `lem:subsampling-alias (07)` | `Pyramids.subsampling_alias`, `Pyramids.subsampling_alias_renorm`, `Pyramids.aliasSum` |
| `lem:subsampling-symbol-bounds (07)` | `Pyramids.subsampling_symbol_bounds_1`, `Pyramids.subsampling_symbol_bounds_2`, `Pyramids.subsTildeD_aliasPt_ge` |
| `prop:subsampling-discrepancy (07)` | `Pyramids.subsampling_discrepancy_1`, `Pyramids.subsampling_discrepancy_2`, `Pyramids.subsampling_discrepancy_3`, `Pyramids.subsampling_discrepancy_4`, `Pyramids.subsampling_discrepancy_4_lower` |
| `lem:dyadic-coefficient-bound (07)` | `Pyramids.dyadic_coefficient_bound` |
| `def:computed-pyramid-levels (07)` | `Pyramids.computedLevel`, `Pyramids.continuumTransfer`, `Pyramids.continuumLevelKernel`, `Pyramids.sampledLevel` |
| `prop:transfer-uniformly-close (07)` | `Pyramids.sampledLevel_summable_poisson`, `Pyramids.transfer_uniformly_close`, `Pyramids.transfer_uniformly_close_sample`, `Pyramids.transfer_uniformly_close_sampled_levels` |
| `lem:alias-sum-levels (07)` | `Pyramids.transfer_uniformly_close_alias`, `Pyramids.alias_sum_le`, `Pyramids.alias_sum_one_ge` |
| `prop:ring-quadrature (07)` | `Pyramids.ring_quadrature_1`, `Pyramids.ring_quadrature_2`, `Pyramids.ring_quadrature_3` |
| `cor:ring-cascade-error (07)` | `Pyramids.ring_cascade_error` |
| `lem:no-regular-ring (07)` | `Pyramids.no_regular_ring` |
| `lem:affine-jet (08)` | `Pyramids.affine_jet_tensor`, `Pyramids.affine_jet_orbit` |
| `prop:matern-hessian (08)` | `Pyramids.matern_hessian_gradient`, `Pyramids.matern_hessian_riesz`, `Pyramids.matern_hessian_traceless`, `Pyramids.matern_hessian_not_kernel` |
| `cor:hessian-from-level-difference (08)` | `Pyramids.hessian_from_level_difference` |
| `prop:grid-jet (08)` | `Pyramids.grid_jet_notation`, `Pyramids.grid_jet_1`, `Pyramids.grid_jet_2`, `Pyramids.grid_jet_2_no_kernel`, `Pyramids.grid_jet_3`, `Pyramids.grid_jet_4`, `Pyramids.grid_jet_4_kernel`, `Pyramids.grid_jet_5`, `Pyramids.grid_jet_5_not_little_o`, `Pyramids.grid_jet_5_root` |
| `prop:recursion-helmholtz (02)` | `Pyramids.recursion_line_transforms`, `Pyramids.recursion_line_passes`, `Pyramids.recursion_line_increment`, `Pyramids.recursion_grid_transform`, `Pyramids.recursion_grid_green`, `Pyramids.recursion_grid_factor`, `Pyramids.recursion_grid_passes` |
| `def:family-dimension-d (03)` | `Pyramids.IsLawHemigroup`, `Pyramids.IsNondegenerateLaws`, `Pyramids.IsFamily`, `Pyramids.IsSymmetricLaws`, `Pyramids.IsSymmetricFamily`, `Pyramids.IsRotationInvariantLaws`, `Pyramids.IsIsotropicFamily`, `Pyramids.IsCovariantAt`, `Pyramids.IsLamCovariant` |
| `lem:family-dilations (03)` | `Pyramids.family_dilations_1`, `Pyramids.family_dilations_2`, `Pyramids.family_dilations_3_exists`, `Pyramids.family_dilations_3_relabel`, `Pyramids.family_dilations_3_unique`, `Pyramids.family_dilations_4` |
| `def:knots-and-ladder (03)` | `Pyramids.qPowers`, `Pyramids.knotKernel`, `Pyramids.ladder` |
| `def:strata (03)` | `Pyramids.IsFullyCovariantLaws` |
| `def:matern-pyramid-data (04)` | `Pyramids.maternStep`, `Pyramids.maternExponent`, `Pyramids.besselProfile` |
| `thm:matern-pyramid (04)` | `Pyramids.matern_pyramid_5_limit_exists`, `Pyramids.bessel_profile_1`, `Pyramids.matern_pyramid_1_admissible`, `Pyramids.matern_pyramid_1_exists`, `Pyramids.matern_pyramid_1_family`, `Pyramids.matern_pyramid_1_mixture`, `Pyramids.matern_pyramid_2_equation`, `Pyramids.matern_pyramid_2_family`, `Pyramids.matern_pyramid_3_marginal`, `Pyramids.matern_pyramid_3_polya`, `Pyramids.matern_pyramid_3_counts`, `Pyramids.matern_pyramid_4_series`, `Pyramids.matern_pyramid_4`, `Pyramids.matern_pyramid_5_limit`, `Pyramids.matern_pyramid_5_classA`, `Pyramids.matern_pyramid_5_multiples`, `Pyramids.matern_pyramid_5_weak`, `Pyramids.matern_pyramid_5_kernels` |
| `lem:no-first-order-factorization (04)` | `Pyramids.no_first_order_factorization`, `Pyramids.first_order_factorization_line` |
| `def:implicit-euler-principle (04)` | `Pyramids.HasImplicitEulerPrinciple`, `Pyramids.IsNMax`, `Pyramids.IsNMin` |
| `prop:stage-lemma (04)` | `Pyramids.stage_lemma_1`, `Pyramids.stage_lemma_1_helmholtz`, `Pyramids.stage_lemma_2`, `Pyramids.stage_lemma_3`, `Pyramids.stage_lemma_3_rotation` |
| `thm:selection-stratum-two (04)` | `Pyramids.selection_stratum_two_1`, `Pyramids.selection_stratum_two_1_ladder`, `Pyramids.selection_stratum_two_1_free`, `Pyramids.selection_stratum_two_2`, `Pyramids.selection_stratum_two_2_converse`, `Pyramids.selection_stratum_two_3`, `Pyramids.selection_stratum_two_4_gaussian`, `Pyramids.selection_stratum_two_4_frame`, `Pyramids.selection_stratum_two_4_axis`, `Pyramids.selection_stratum_two_2_converse_family`, `Pyramids.maternPyramid_gauge_family`, `Pyramids.selection_stratum_two_2_converse_gauge` |
| `def:grid-family (05)` | `Pyramids.IsStencilResolvent`, `Pyramids.stencilFamily`, `Pyramids.maskPowers` |
| `def:exact-senses (05)` | `Pyramids.IsExactLawArray`, `Pyramids.IsExactSampleArray`, `Pyramids.latticePt`, `Pyramids.IsExactSubsampleIn`, `Pyramids.IsExactLatticePyramid` |
| `def:exact-grid-pyramid (05)` | `Pyramids.IsLatticeMask`, `Pyramids.dilLadder`, `Pyramids.CarriesLatticeLadder`, `Pyramids.IsSORotationInvariant`, `Pyramids.IsIsotropicCarrier` |
| `prop:grid-pyramid-not-isotropic (05)` | `Pyramids.grid_pyramid_not_isotropic_union`, `Pyramids.grid_pyramid_not_isotropic_1`, `Pyramids.grid_pyramid_not_isotropic_2`, `Pyramids.grid_pyramid_not_isotropic_3` |
| `prop:resolvent-masks-exact (05)` | `Pyramids.resolvent_masks_exact_1`, `Pyramids.resolvent_masks_exact_2`, `Pyramids.resolvent_masks_exact_3`, `Pyramids.resolvent_masks_exact_4_five`, `Pyramids.resolvent_masks_exact_4_nine`, `Pyramids.resolvent_masks_exact_4_general` |
| `lem:cosine-bounds (05)` | `Pyramids.cosine_bounds` |
| `prop:discrete-helmholtz (05)` | `Pyramids.discrete_helmholtz_kernel`, `Pyramids.discrete_helmholtz_cascade`, `Pyramids.discrete_helmholtz_invariance`, `Pyramids.discrete_helmholtz_symbol`, `Pyramids.discrete_helmholtz_line`, `Pyramids.discrete_helmholtz_increment_translation` |
| `def:nine-point-laplacian (05)` | `Pyramids.gcos`, `Pyramids.fivePointSymbol`, `Pyramids.ninePointLap`, `Pyramids.ninePointSymbol`, `Pyramids.ninePointPhase` |
| `lem:nine-point-symbol (05)` | `Pyramids.nine_point_symbol` |
| `prop:nine-point-family (05)` | `Pyramids.nine_point_family_1`, `Pyramids.nine_point_family_2`, `Pyramids.nine_point_family_2_invariance` |

## Licence

Lean sources under Apache 2.0, text under CC BY 4.0 (`LICENSES/`).
