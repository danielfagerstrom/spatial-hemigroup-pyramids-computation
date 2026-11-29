/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SeparableFrame
import Pyramids.RecursionHelmholtz
import AffineHemigroup.MaternOrbit
import AffineHemigroup.RationalSymbols
import AffineHemigroup.DiagonalStable
import AffineHemigroup.Defs.Operators

/-!
# `prop:separable-frame`, clause (1): the Matérn frame families

Blueprint: `blueprint/src/parts/07-computation.tex`. Wave 2, group J, Q-0281.

The Matérn increments on the line are the convolution powers of the mixtures
`(s²/t²) δ₀ + (1 - s²/t²) ℓ_t`, now for `0 ≤ s < t` (`prop:recursion-helmholtz`(1) has `s > 0`);
their transforms telescope, which is the cascade, by uniqueness of the transform. The two identities
for functions: `(A_*μ) * f = D_A[μ * D_A⁻¹f]` holds at every point, by the change of variables
`y = Az` of the linear homeomorphism `A`; and convolution with a product law is the composition of
the axis convolutions almost everywhere, by writing the product law as the convolution of the images
`(y ↦ y eᵢ)_*νᵢ` and using `(μ * ν) * f = μ * (ν * f)` a.e. (Fubini at each `x` where `f(x - ·)` is
integrable, which is a.e. `x` by Tonelli and the measure-preserving shear `(x, y) ↦ (x - y, y)`).
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Matrix ProbabilityTheory Complex
open ScaleSpace (convPow isProbabilityMeasure_convPow_real laplaceDensity)
open scoped Topology RealInnerProductSpace ENNReal

variable {d : ℕ}

/-! ## The Matérn increments on the line, from `s = 0` -/

theorem maternLineMix_isProb {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    IsProbabilityMeasure (maternLineMix s t) := by
  have hq0 : 0 ≤ s ^ 2 / t ^ 2 := by positivity
  have hq1 : s ^ 2 / t ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hs hst 2
  have hq1' : 0 ≤ 1 - s ^ 2 / t ^ 2 := by linarith
  haveI : Fact (0 < t) := ⟨ht⟩
  constructor
  rw [maternLineMix, Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add hq0 hq1', add_sub_cancel, ENNReal.ofReal_one]

theorem charFun_maternLineMix {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) (ω : ℝ) :
    charFun (maternLineMix s t) ω = (((1 + s ^ 2 * ω ^ 2) / (1 + t ^ 2 * ω ^ 2) : ℝ) : ℂ) := by
  have hq0 : 0 ≤ s ^ 2 / t ^ 2 := by positivity
  have hq1 : s ^ 2 / t ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact pow_le_pow_left₀ hs hst 2
  have hq1' : 0 ≤ 1 - s ^ 2 / t ^ 2 := by linarith
  haveI : Fact (0 < t) := ⟨ht⟩
  have hmix : charFun (maternLineMix s t) ω =
      ((s ^ 2 / t ^ 2 : ℝ) : ℂ) + ((1 - s ^ 2 / t ^ 2 : ℝ) : ℂ) *
        fourierLine (laplaceDensity t) ω := by
    have hb : ∀ (m : Measure ℝ) [IsFiniteMeasure m] (c : ℝ),
        Integrable (fun x : ℝ => cexp (⟪x, ω⟫ * I)) (ENNReal.ofReal c • m) := by
      intro m _ c
      refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
      refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => ?_)
      rw [Complex.norm_exp_ofReal_mul_I]
    rw [maternLineMix, charFun_apply, integral_add_measure (hb _ _) (hb _ _),
      integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hq0,
      ENNReal.toReal_ofReal hq1', ← charFun_apply, ← charFun_apply, charFun_dirac,
      charFun_laplaceLaw ht]
    simp [Complex.real_smul]
  rw [hmix, fourierLine_laplace ht]
  have h1 : (0 : ℝ) < 1 + t ^ 2 * ω ^ 2 := by positivity
  have e : (1 + s ^ 2 * ω ^ 2) / (1 + t ^ 2 * ω ^ 2) =
      s ^ 2 / t ^ 2 + (1 - s ^ 2 / t ^ 2) * (1 + t ^ 2 * ω ^ 2)⁻¹ := by
    field_simp
    ring
  rw [e]
  push_cast
  ring

theorem isProbabilityMeasure_maternLineInc (γ : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IsProbabilityMeasure (maternLineInc γ s t) := by
  by_cases h : s = t
  · rw [maternLineInc, if_pos h]; infer_instance
  · haveI := maternLineMix_isProb hs hst (lt_of_le_of_lt hs (lt_of_le_of_ne hst h))
    rw [maternLineInc, if_neg h]
    exact isProbabilityMeasure_convPow_real _ γ

/-- The transform of the Matérn increment, for `0 ≤ s ≤ t`. -/
theorem charFun_maternLineInc (γ : ℕ) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ω : ℝ) :
    charFun (maternLineInc γ s t) ω =
      ((((1 + s ^ 2 * ω ^ 2) / (1 + t ^ 2 * ω ^ 2)) ^ γ : ℝ) : ℂ) := by
  by_cases h : s = t
  · subst h
    have h1 : (0 : ℝ) < 1 + s ^ 2 * ω ^ 2 := by positivity
    rw [maternLineInc, if_pos rfl, charFun_dirac, div_self h1.ne', one_pow]
    simp
  · have ht : 0 < t := lt_of_le_of_lt hs (lt_of_le_of_ne hst h)
    haveI := maternLineMix_isProb hs hst ht
    rw [maternLineInc, if_neg h, charFun_convPow_real, charFun_maternLineMix hs hst ht]
    push_cast
    rfl

/-- The Matérn increments are a cascade on the line, including at `s = 0`. -/
theorem maternLineInc_isLineCascade (γ : ℕ) : IsLineCascade (maternLineInc γ) where
  isProbability _ _ hs hss' := isProbabilityMeasure_maternLineInc γ hs hss'
  diag s _ := by rw [maternLineInc, if_pos rfl]
  cascade s s' s'' hs h1 h2 := by
    haveI := isProbabilityMeasure_maternLineInc γ hs (h1.trans h2)
    haveI := isProbabilityMeasure_maternLineInc γ (hs.trans h1) h2
    haveI := isProbabilityMeasure_maternLineInc γ hs h1
    refine Measure.ext_of_charFun (funext fun ω => ?_)
    rw [charFun_conv, charFun_maternLineInc γ hs (h1.trans h2),
      charFun_maternLineInc γ (hs.trans h1) h2, charFun_maternLineInc γ hs h1]
    have a : (0 : ℝ) < 1 + s' ^ 2 * ω ^ 2 := by positivity
    have b : (0 : ℝ) < 1 + s'' ^ 2 * ω ^ 2 := by positivity
    have e : (1 + s ^ 2 * ω ^ 2) / (1 + s'' ^ 2 * ω ^ 2) =
        (1 + s' ^ 2 * ω ^ 2) / (1 + s'' ^ 2 * ω ^ 2) *
          ((1 + s ^ 2 * ω ^ 2) / (1 + s' ^ 2 * ω ^ 2)) := by
      field_simp
    rw [e, mul_pow, Complex.ofReal_mul]

/-- At `s = 0` the Matérn increment is `ℓ_t^{*γ}`. -/
theorem maternLineInc_zero (γ : ℕ) {t : ℝ} (ht : 0 < t) :
    maternLineInc γ 0 t =
      convPow ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (laplaceDensity t x))
        γ := by
  rw [maternLineInc, if_neg ht.ne]
  congr 1
  simp [maternLineMix]

/-! ## Convolution with a measure on `ℝ^d` -/

section Conv

variable {μ : Measure (Rd d)}

/-- If `f = g` a.e., then for a.e. `x`, `f(x - ·) = g(x - ·)` `μ`-a.e. -/
theorem ae_comp_sub_eq [SFinite μ] {f g : Rd d → ℝ} (hfg : f =ᵐ[volume] g) :
    ∀ᵐ x ∂volume, ∀ᵐ y ∂μ, f (x - y) = g (x - y) := by
  have hT := (measurePreserving_sub_prod (volume : Measure (Rd d)) μ).quasiMeasurePreserving
  have h1 : (fun p : Rd d × Rd d => f p.1) =ᵐ[(volume : Measure (Rd d)).prod μ]
      fun p => g p.1 :=
    (Measure.quasiMeasurePreserving_fst).ae_eq_comp hfg
  exact Measure.ae_ae_of_ae_prod (hT.ae_eq_comp h1)

theorem convd_ae_congr [SFinite μ] {f g : Rd d → ℝ} (hfg : f =ᵐ[volume] g) :
    convd μ f =ᵐ[volume] convd μ g := by
  filter_upwards [ae_comp_sub_eq (μ := μ) hfg] with x hx
  exact integral_congr_ae hx

/-- For `f ∈ L¹` and `μ` finite, `f(x - ·)` is `μ`-integrable for a.e. `x`. -/
theorem integrable_comp_sub_ae [IsFiniteMeasure μ] {f : Rd d → ℝ} (hf : Integrable f) :
    ∀ᵐ x ∂volume, Integrable (fun y => f (x - y)) μ := by
  have hT := measurePreserving_sub_prod (volume : Measure (Rd d)) μ
  have h1 : Integrable (fun p : Rd d × Rd d => f p.1) ((volume : Measure (Rd d)).prod μ) :=
    hf.comp_fst μ
  have h2 : Integrable ((fun p : Rd d × Rd d => f p.1) ∘ fun z : Rd d × Rd d => (z.1 - z.2, z.2))
      ((volume : Measure (Rd d)).prod μ) :=
    (hT.integrable_comp h1.aestronglyMeasurable).2 h1
  exact h2.prod_right_ae

/-- `((μ * ν) * f)(x) = (μ * (ν * f))(x)` wherever `f(x - ·)` is `μ * ν`-integrable. -/
theorem convd_conv_apply {ν : Measure (Rd d)} [SFinite μ] [SFinite ν] (f : Rd d → ℝ) (x : Rd d)
    (hx : Integrable (fun z => f (x - z)) (μ ∗ ν)) :
    convd (μ ∗ ν) f x = convd μ (convd ν f) x := by
  have hadd : AEMeasurable (fun p : Rd d × Rd d => p.1 + p.2) (μ.prod ν) :=
    measurable_add.aemeasurable
  have hm : μ ∗ ν = (μ.prod ν).map fun p => p.1 + p.2 := rfl
  rw [hm] at hx
  have hi : Integrable (fun p : Rd d × Rd d => f (x - (p.1 + p.2))) (μ.prod ν) :=
    (integrable_map_measure hx.aestronglyMeasurable hadd).1 hx
  simp only [convd]
  rw [hm, integral_map hadd hx.aestronglyMeasurable, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [sub_add_eq_sub_sub]

theorem convd_conv_ae {ν : Measure (Rd d)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Rd d → ℝ} (hf : Integrable f) : convd (μ ∗ ν) f =ᵐ[volume] convd μ (convd ν f) := by
  filter_upwards [integrable_comp_sub_ae (μ := μ ∗ ν) hf] with x hx
  exact convd_conv_apply f x hx

end Conv

/-! ## The axis convolutions -/

/-- **The image of a law on `ℝ` on the `i`-th axis**, `(y ↦ y eᵢ)_*ν`. -/
noncomputable def axisPush (i : Fin d) (ν : Measure ℝ) : Measure (Rd d) :=
  ν.map fun y => y • ebasis i

theorem measurableEmbedding_smul_ebasis (i : Fin d) :
    MeasurableEmbedding fun y : ℝ => y • ebasis i := by
  have hiso : Isometry fun y : ℝ => y • ebasis i := by
    refine Isometry.of_dist_eq fun y y' => ?_
    rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul_ebasis, Real.norm_eq_abs]
  exact hiso.isClosedEmbedding.measurableEmbedding

theorem axisConv_eq_convd (i : Fin d) (ν : Measure ℝ) (g : Rd d → ℝ) (x : Rd d) :
    axisConv i ν g x = convd (axisPush i ν) g x := by
  rw [convd, axisPush, (measurableEmbedding_smul_ebasis i).integral_map]
  rfl

theorem isProbabilityMeasure_axisPush (i : Fin d) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (axisPush i ν) :=
  Measure.isProbabilityMeasure_map (measurableEmbedding_smul_ebasis i).measurable.aemeasurable

theorem charFun_axisPush (i : Fin d) (ν : Measure ℝ) (ω : Rd d) :
    charFun (axisPush i ν) ω = charFun ν (ω i) := by
  rw [charFun_apply, charFun_apply, axisPush, (measurableEmbedding_smul_ebasis i).integral_map]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp [inner_smul_left, ebasis, EuclideanSpace.inner_single_left, mul_comm]

/-- The product law is the convolution of the axis images of its factors. -/
theorem prodLaw_eq_convList (ν : Fin d → Measure ℝ) (hν : ∀ i, IsProbabilityMeasure (ν i)) :
    prodLaw ν = convList ((List.finRange d).map fun i => axisPush i (ν i)) := by
  have hl : ∀ μ ∈ (List.finRange d).map (fun i => axisPush i (ν i)), IsProbabilityMeasure μ := by
    intro μ hμ
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hμ
    haveI := hν i
    exact isProbabilityMeasure_axisPush i (ν i)
  obtain ⟨hprob, hchar⟩ := convList_charFun _ hl
  haveI := isProbabilityMeasure_prodLaw ν hν
  refine eq_of_charFun_eq fun ω => ?_
  rw [hchar, charFun_prodLaw ν hν, List.map_map, Fin.prod_univ_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp only [Function.comp_apply, charFun_axisPush]

theorem convd_foldr_axisConv_ae (ν : Fin d → Measure ℝ) (hν : ∀ i, IsProbabilityMeasure (ν i))
    (l : List (Fin d)) {f : Rd d → ℝ} (hf : Integrable f) :
    convd (convList (l.map fun i => axisPush i (ν i))) f =ᵐ[volume]
      l.foldr (fun i g => axisConv i (ν i) g) f := by
  induction l with
  | nil =>
    refine Eventually.of_forall fun x => ?_
    simp [convList, convd, integral_dirac]
  | cons i l ih =>
    have hl : ∀ μ ∈ l.map (fun i => axisPush i (ν i)), IsProbabilityMeasure μ := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hμ
      haveI := hν j
      exact isProbabilityMeasure_axisPush j (ν j)
    haveI := (convList_charFun _ hl).1
    haveI := hν i
    haveI := isProbabilityMeasure_axisPush i (ν i)
    rw [List.map_cons, convList, List.foldr_cons]
    filter_upwards [convd_conv_ae (μ := axisPush i (ν i))
      (ν := convList (l.map fun i => axisPush i (ν i))) hf,
      convd_ae_congr (μ := axisPush i (ν i)) ih] with x h1 h2
    rw [h1, h2, axisConv_eq_convd]

/-- **Convolution with a product law is the composition of the axis convolutions**, a.e. -/
theorem convd_prodLaw_ae (ν : Fin d → Measure ℝ) (hν : ∀ i, IsProbabilityMeasure (ν i))
    {f : Rd d → ℝ} (hf : Integrable f) :
    convd (prodLaw ν) f =ᵐ[volume] axisConvAll ν f := by
  rw [prodLaw_eq_convList ν hν]
  exact convd_foldr_axisConv_ae ν hν _ hf

/-! ## The frame identity -/

/-- **`(A_*μ) * f = D_A[μ * D_A⁻¹f]`**, at every point, for `A ∈ GL(d)`. -/
theorem convd_push_eq_dilFun {A : Mat d} (hA : A ∈ glSet d) (P : Measure (Rd d))
    (f : Rd d → ℝ) (x : Rd d) :
    convd (push A P) f x = dilFun A (convd P (dilFun A⁻¹ f)) x := by
  have hAu : IsUnit A.det := hA
  let e : Rd d ≃L[ℝ] Rd d := ContinuousLinearEquiv.equivOfInverse (lin A) (lin A⁻¹)
    (fun y => lin_inv_mul_apply hAu y) (fun y => lin_mul_inv_apply hAu y)
  have hpush : push A P = P.map e.toHomeomorph.toMeasurableEquiv := rfl
  have hdet : A.det ≠ 0 := hAu.ne_zero
  simp only [convd, dilFun]
  rw [hpush, integral_map_equiv, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f (x - lin A y) = _
  dsimp only
  rw [Matrix.nonsing_inv_nonsing_inv A hAu, map_sub, lin_mul_inv_apply hAu, det_nonsing_inv,
    Ring.inverse_eq_inv', abs_inv, inv_inv, inv_mul_cancel_left₀ (abs_ne_zero.2 hdet)]

/-- **The two sides of the frame identity converge absolutely together** (review round 2 of the
computation paper, D1): for `A ∈ GL(d)`, any measure `P` and any `f`, at every point `x` the
integrand `y ↦ f(x - y)` of `(A_*P) * f` is integrable for `A_*P` exactly when the integrand
`z ↦ (D_A⁻¹f)(A⁻¹x - z)` of `P * D_A⁻¹f` at `A⁻¹x` is integrable for `P`. The linear change of
variables `y = Az` carries one to `|det A|` times the other. With `convd_push_eq_dilFun`, the frame
identity holds at every point at which either side converges absolutely, and then both do. -/
theorem convd_push_integrable_iff {A : Mat d} (hA : A ∈ glSet d) (P : Measure (Rd d))
    (f : Rd d → ℝ) (x : Rd d) :
    Integrable (fun y => f (x - y)) (push A P) ↔
      Integrable (fun z => dilFun A⁻¹ f (lin A⁻¹ x - z)) P := by
  have hAu : IsUnit A.det := hA
  let e : Rd d ≃L[ℝ] Rd d := ContinuousLinearEquiv.equivOfInverse (lin A) (lin A⁻¹)
    (fun y => lin_inv_mul_apply hAu y) (fun y => lin_mul_inv_apply hAu y)
  have hpush : push A P = P.map e.toHomeomorph.toMeasurableEquiv := rfl
  have hdet : A.det ≠ 0 := hAu.ne_zero
  have hfun : (fun z => dilFun A⁻¹ f (lin A⁻¹ x - z)) = fun z => |A.det| * f (x - lin A z) := by
    funext z
    simp only [dilFun]
    rw [Matrix.nonsing_inv_nonsing_inv A hAu, map_sub, lin_mul_inv_apply hAu, det_nonsing_inv,
      Ring.inverse_eq_inv', abs_inv, inv_inv]
  rw [hpush, integrable_map_equiv, hfun]
  exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (abs_ne_zero.2 hdet))
    (fun z => f (x - lin A z))).symm

/-- **`prop:separable-frame`(1)**, the Matérn frame families: for integers `γᵢ ≥ 0`, the Matérn
increments of index `γᵢ` on the line satisfy the cascade hypothesis of `prop:frame-families`,
including at `s = 0`, with transforms `((1 + s²ω²)/(1 + s'²ω²))^{γᵢ}` and `ν⁽ⁱ⁾_{0,s} = ℓ_s^{*γᵢ}`;
and for `A ∈ GL(d)` and `f ∈ L¹(ℝ^d)`, `μ_{A;s,s'} * f = D_A[μ^⊗_{s,s'} * (D_A⁻¹f)]`, convolution
with `μ^⊗_{s,s'}` being the composition of the `d` one-dimensional convolutions along the axes. -/
theorem separable_frame_matern (γ : Fin d → ℕ) :
    (∀ i, IsLineCascade (maternLineInc (γ i))) ∧
      (∀ i, ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → 0 < s' → ∀ ω : ℝ,
        charFun (maternLineInc (γ i) s s') ω =
          ((((1 + s ^ 2 * ω ^ 2) / (1 + s' ^ 2 * ω ^ 2)) ^ (γ i) : ℝ) : ℂ)) ∧
      (∀ i, ∀ s' : ℝ, 0 < s' → maternLineInc (γ i) 0 s' =
        convPow ((volume : Measure ℝ).withDensity fun x => ENNReal.ofReal (laplaceDensity s' x))
          (γ i)) ∧
      ∀ A ∈ glSet d, ∀ s s' : Fin d → ℝ, 0 ≤ s → s ≤ s' → ∀ f : Rd d → ℝ, Integrable f →
        (convd (frameFamily (fun i => maternLineInc (γ i)) A s s') f =ᵐ[volume]
            dilFun A (convd (prodLaw fun i => maternLineInc (γ i) (s i) (s' i)) (dilFun A⁻¹ f))) ∧
          convd (prodLaw fun i => maternLineInc (γ i) (s i) (s' i)) f =ᵐ[volume]
            axisConvAll (fun i => maternLineInc (γ i) (s i) (s' i)) f := by
  refine ⟨fun i => maternLineInc_isLineCascade (γ i),
    fun i s s' hs hss' _ ω => charFun_maternLineInc (γ i) hs hss' ω,
    fun i s' hs' => maternLineInc_zero (γ i) hs', fun A hA s s' hs hss' f hf => ⟨?_, ?_⟩⟩
  · exact Eventually.of_forall fun x => convd_push_eq_dilFun hA _ f x
  · exact convd_prodLaw_ae _ (fun i => isProbabilityMeasure_maternLineInc _ (hs i) (hss' i)) hf

end Pyramids
