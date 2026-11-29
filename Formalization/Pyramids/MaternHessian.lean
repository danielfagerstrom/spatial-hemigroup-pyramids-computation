/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import AffineHemigroup.MaternKernel
import AffineHemigroup.GaussMixture
import Pyramids.Defs.PaperVI
import Pyramids.Matern.MaternChar
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# `prop:matern-hessian`(1): the gradient of the Matérn scale space of index `1` is kernel-side

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:matern-hessian`. Wave 2, group K, Q-0281.

`G_t(x) := ∫₀^∞ e^{-v} g_{2t²v}(x) dv` has the transform `(1 + t²|ω|²)⁻¹`, so a nonnegative
integrable `G` with that transform equals `G_t` almost everywhere (the uniqueness of the transform
of a finite measure). `H(x) := ∫₀^∞ e^{-v} ∂ₖg_{2t²v}(x) dv` converges absolutely: the first
absolute moment of a coordinate under `N(0, sI)` is `(2s/π)^{1/2}`, so `∫|∂ₖg_s| = (2/πs)^{1/2}`,
and `∫₀^∞ e^{-v}(πv)^{-1/2}dv = 1` gives `‖H‖₁ ≤ 1/t`. Gaussian integration by parts at each `v` and
Fubini give the weak derivative `∂ₖG_t = H`. For `f ∈ L²`, Fubini (the double integral converges by
`|G| * |ψ| ∈ L¹ ∩ L^∞ ⊂ L²`) and the translation of test functions give `∂ₖ(G * f) = H * f`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter ProbabilityTheory Complex
open scoped Topology RealInnerProductSpace ENNReal NNReal

variable {d : ℕ}

/-! ## The first absolute moment of a coordinate of the heat kernel -/

theorem inner_ebasis_right (x : Rd d) (k : Fin d) : ⟪x, ebasis k⟫ = x k := by
  simp [ebasis, EuclideanSpace.inner_single_right]

/-- The `k`-th marginal of `N(0, sI)` is `N(0, s)`. -/
theorem map_coord_gaussVar {s : ℝ} (hs : 0 ≤ s) (k : Fin d) :
    (gaussVar d s).map (fun x : Rd d => x k) = gaussianReal 0 s.toNNReal := by
  have hm : Measurable fun x : Rd d => x k := (EuclideanSpace.proj k).continuous.measurable
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  rw [charFun_gaussianReal, charFun_apply, integral_map hm.aemeasurable (by fun_prop)]
  have h := charFun_gaussVar (d := d) hs (ξ • ebasis k)
  rw [charFun_apply] at h
  have hx : ∀ x : Rd d, ⟪x, ξ • ebasis k⟫ = ⟪x k, ξ⟫ := by
    intro x
    rw [inner_smul_right, inner_ebasis_right]
    simp
  simp_rw [hx] at h
  rw [h, Real.coe_toNNReal _ hs]
  have hn : ‖ξ • ebasis k‖ = |ξ| := by
    rw [norm_smul, Real.norm_eq_abs]
    simp [ebasis]
  rw [hn, sq_abs]
  push_cast
  ring_nf

/-- `∫ |y| dN(0, s) = (2s/π)^{1/2}`. -/
theorem integral_abs_gaussianReal {s : ℝ} (hs : 0 < s) :
    ∫ y, |y| ∂gaussianReal 0 s.toNNReal = Real.sqrt (2 * s / Real.pi) := by
  have hv : s.toNNReal ≠ 0 := by simpa using hs
  rw [integral_gaussianReal_eq_integral_smul hv]
  have hpdf : ∀ y : ℝ, gaussianPDFReal 0 s.toNNReal y • |y| =
      (fun r : ℝ => r * ((Real.sqrt (2 * Real.pi * s))⁻¹ *
        Real.exp (-(1 / (2 * s)) * r ^ 2))) |y| := by
    intro y
    simp only [gaussianPDFReal, Real.coe_toNNReal _ hs.le, smul_eq_mul, sub_zero, sq_abs]
    rw [mul_comm]
    congr 3
    ring
  rw [integral_congr_ae (Eventually.of_forall hpdf), integral_comp_abs
    (f := fun r : ℝ => r * ((Real.sqrt (2 * Real.pi * s))⁻¹ * Real.exp (-(1 / (2 * s)) * r ^ 2)))]
  have hb : 0 < ((1 / (2 * s) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hc := integral_mul_cexp_neg_mul_sq hb
  have hc' : ∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / (2 * s)) * r ^ 2) = s := by
    have : ((∫ r in Ioi (0 : ℝ), r * Real.exp (-(1 / (2 * s)) * r ^ 2) : ℝ) : ℂ) = (s : ℂ) := by
      rw [← integral_complex_ofReal, show (s : ℂ) = (2 * ((1 / (2 * s) : ℝ) : ℂ))⁻¹ by
        push_cast; field_simp, ← hc]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      push_cast
      ring_nf
    exact_mod_cast this
  have hfun : (fun r : ℝ => r * ((Real.sqrt (2 * Real.pi * s))⁻¹ *
      Real.exp (-(1 / (2 * s)) * r ^ 2))) = fun r =>
      (Real.sqrt (2 * Real.pi * s))⁻¹ * (r * Real.exp (-(1 / (2 * s)) * r ^ 2)) := by
    funext r; ring
  rw [hfun, integral_const_mul, hc']
  have hpi := Real.pi_pos
  have h1 : Real.sqrt (2 * Real.pi * s) ≠ 0 := by positivity
  rw [show 2 * s / Real.pi = (2 * s) ^ 2 / (2 * Real.pi * s) by field_simp,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity)]
  field_simp

/-- `∫ |x_k| g_s(x) dx = (2s/π)^{1/2}` for the heat kernel `g_s` on `ℝ^d`. -/
theorem integral_abs_coord_heatKernel {s : ℝ} (hs : 0 < s) (k : Fin d) :
    ∫ x : Rd d, |x k| * heatKernel d s x = Real.sqrt (2 * s / Real.pi) := by
  have hm : Measurable fun x : Rd d => x k := (EuclideanSpace.proj k).continuous.measurable
  have h1 : ∫ x : Rd d, |x k| ∂gaussVar d s = Real.sqrt (2 * s / Real.pi) := by
    rw [← integral_abs_gaussianReal hs, ← map_coord_gaussVar hs.le k,
      integral_map hm.aemeasurable (by fun_prop)]
  rw [← h1, gaussVar_eq_withDensity hs]
  have hdens : (fun x : Rd d => ENNReal.ofReal (heatKernel d s x))
      = fun x => ((Real.toNNReal (heatKernel d s x) : ℝ≥0) : ℝ≥0∞) := by
    funext x; rfl
  rw [hdens, integral_withDensity_eq_integral_smul
    ((continuous_heatKernel.measurable).real_toNNReal)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (heatKernel_nonneg hs x), smul_eq_mul, mul_comm]

theorem integrable_abs_coord_heatKernel {s : ℝ} (hs : 0 < s) (k : Fin d) :
    Integrable fun x : Rd d => |x k| * heatKernel d s x := by
  refine Integrable.of_integral_ne_zero ?_
  rw [integral_abs_coord_heatKernel hs]
  have := Real.pi_pos
  positivity

/-- **`∂ₖg_s(x) = -(x_k/s) g_s(x)`**, the integrand of `H`. -/
noncomputable def heatGrad (k : Fin d) (s : ℝ) (x : Rd d) : ℝ := -(x k) / s * heatKernel d s x

theorem continuous_heatGrad (k : Fin d) (s : ℝ) : Continuous (heatGrad (d := d) k s) := by
  unfold heatGrad
  exact ((EuclideanSpace.proj k).continuous.neg.div_const s).mul continuous_heatKernel

theorem integrable_heatGrad {s : ℝ} (hs : 0 < s) (k : Fin d) :
    Integrable (heatGrad (d := d) k s) := by
  refine ((integrable_abs_coord_heatKernel hs k).div_const s).mono'
    (continuous_heatGrad k s).aestronglyMeasurable (Eventually.of_forall fun x => le_of_eq ?_)
  rw [heatGrad, Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos hs,
    abs_of_nonneg (heatKernel_nonneg hs x)]
  ring

theorem integral_abs_heatGrad {s : ℝ} (hs : 0 < s) (k : Fin d) :
    ∫ x : Rd d, |heatGrad k s x| = Real.sqrt (2 * s / Real.pi) / s := by
  have h : ∀ x : Rd d, |heatGrad k s x| = (|x k| * heatKernel d s x) / s := by
    intro x
    rw [heatGrad, abs_mul, abs_div, abs_neg, abs_of_pos hs, abs_of_nonneg (heatKernel_nonneg hs x)]
    ring
  simp_rw [h]
  rw [integral_div, integral_abs_coord_heatKernel hs]

/-- The derivative of the heat kernel. -/
theorem hasFDerivAt_heatKernel (s : ℝ) (x : Rd d) :
    HasFDerivAt (heatKernel d s) ((-(heatKernel d s x) / s) • innerSL ℝ x) x := by
  have h1 : HasFDerivAt (fun x : Rd d => ‖x‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have h2 := ((h1.const_mul (-1 / (2 * s))).exp).const_mul ((2 * Real.pi * s) ^ (-(d : ℝ) / 2))
  have hfun : heatKernel d s =
      fun y => (2 * Real.pi * s) ^ (-(d : ℝ) / 2) * Real.exp (-1 / (2 * s) * ‖y‖ ^ 2) := by
    funext y
    simp only [heatKernel]
    congr 2
    ring
  rw [hfun]
  refine h2.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_ofNat, Pi.mul_apply, Pi.ofNat_apply]
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · field_simp

theorem fderiv_heatKernel_apply (s : ℝ) (x : Rd d) (k : Fin d) :
    fderiv ℝ (heatKernel d s) x (ebasis k) = heatGrad k s x := by
  rw [(hasFDerivAt_heatKernel s x).fderiv, heatGrad, FunLike.coe_smul,
    Pi.smul_apply, innerSL_apply_apply, inner_ebasis_right, smul_eq_mul]
  ring

/-! ## Test functions -/

/-- **Gaussian integration by parts**: `∫ g_s ∂ₖφ = -∫ (∂ₖg_s) φ` for a test function `φ`. -/
theorem integral_heatKernel_mul_fderiv {s : ℝ} (hs : 0 < s) (k : Fin d) {φ : Rd d → ℂ}
    (hφ : IsTestFn φ) :
    ∫ x, ((heatKernel d s x : ℝ) : ℂ) * fderiv ℝ φ x (ebasis k) =
      -∫ x, ((heatGrad k s x : ℝ) : ℂ) * φ x := by
  have hφd := hφ.differentiable
  have hφc : Continuous φ := hφd.continuous
  have hψc := hφ.continuous_fderiv_apply (ebasis k)
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφ.2
  obtain ⟨C', hC'⟩ := hψc.bounded_above_of_compact_support (hφ.hasCompactSupport_fderiv_apply _)
  have hf : ∀ x, HasFDerivAt (fun y => ((heatKernel d s y : ℝ) : ℂ))
      (Complex.ofRealCLM.comp ((-(heatKernel d s x) / s) • innerSL ℝ x)) x :=
    fun x => Complex.ofRealCLM.hasFDerivAt.comp x (hasFDerivAt_heatKernel s x)
  have hfd : ∀ x, fderiv ℝ (fun y => ((heatKernel d s y : ℝ) : ℂ)) x (ebasis k) =
      ((heatGrad k s x : ℝ) : ℂ) := by
    intro x
    rw [(hf x).fderiv, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
      ← (hasFDerivAt_heatKernel s x).fderiv, fderiv_heatKernel_apply]
  have hgi : Integrable fun x => ((heatKernel d s x : ℝ) : ℂ) := (integrable_heatKernel hs).ofReal
  have hgg : Integrable fun x => ((heatGrad k s x : ℝ) : ℂ) := (integrable_heatGrad hs k).ofReal
  have key := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun y => ((heatKernel d s y : ℝ) : ℂ)) (g := φ) (v := ebasis k) (μ := volume)
    (by simp_rw [hfd]; exact hgg.mul_bdd hφc.aestronglyMeasurable (Eventually.of_forall hC))
    (hgi.mul_bdd hψc.aestronglyMeasurable (Eventually.of_forall hC'))
    (hgi.mul_bdd hφc.aestronglyMeasurable (Eventually.of_forall hC))
    (fun x _ => (hf x).differentiableAt) (fun x _ => hφd x)
  rw [key]
  simp_rw [hfd]

/-! ## The kernel `G_t` as a Gaussian mixture -/

/-- **`G_t(x) := ∫₀^∞ e^{-v} g_{2t²v}(x) dv`**, the density of the Matérn law of index `1` at
`Σ = t²I` (`prop:affine-orbits`(4) at `γ = 1`: the law of `t√(2V) Z` with `V` exponential). -/
noncomputable def maternMix (d : ℕ) (t : ℝ) (x : Rd d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x

theorem measurable_maternMixJoint (t : ℝ) :
    Measurable (fun p : Rd d × ℝ => Real.exp (-p.2) * heatKernel d (2 * (t ^ 2 * p.2)) p.1) := by
  unfold heatKernel
  fun_prop

theorem integrable_maternMixJoint {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : Rd d × ℝ => Real.exp (-p.2) * heatKernel d (2 * (t ^ 2 * p.2)) p.1)
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (measurable_maternMixJoint t).aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v (hv : 0 < v) =>
    show Integrable (fun x : Rd d => Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x) volume from
      (integrable_heatKernel (by positivity)).const_mul _), ?_⟩
  have hexp : IntegrableOn (fun v : ℝ => Real.exp (-v)) (Ioi 0) := by
    have := Real.GammaIntegral_convergent (s := 1) one_pos
    simpa using this
  refine hexp.congr_fun (fun v (hv : 0 < v) => ?_) measurableSet_Ioi
  have hn : (fun x : Rd d => ‖Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x‖) =
      fun x => Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x := by
    funext x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (heatKernel_nonneg (by positivity) x))]
  change Real.exp (-v) = ∫ x, ‖Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x‖
  rw [hn, integral_const_mul, integral_heatKernel_volume (by positivity), mul_one]

theorem maternMix_nonneg {t : ℝ} (ht : 0 < t) (x : Rd d) : 0 ≤ maternMix d t x :=
  setIntegral_nonneg measurableSet_Ioi fun v (hv : 0 < v) =>
    mul_nonneg (Real.exp_pos _).le (heatKernel_nonneg (by positivity) x)

theorem integrable_maternMix {t : ℝ} (ht : 0 < t) : Integrable (maternMix d t) :=
  (integrable_maternMixJoint (d := d) ht).integral_prod_left

/-- **`Ĝ_t(ω) = (1 + t²|ω|²)⁻¹`**. -/
theorem fourierPlus_maternMix {t : ℝ} (ht : 0 < t) (ζ : Rd d) :
    fourierPlus (fun y => (maternMix d t y : ℂ)) ζ = (((1 + t ^ 2 * ‖ζ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  have hint := integrable_maternMixJoint (d := d) ht
  have hmeas : Measurable fun p : Rd d × ℝ => Complex.exp (((⟪ζ, p.1⟫ : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-p.2) * heatKernel d (2 * (t ^ 2 * p.2)) p.1 : ℝ) : ℂ) :=
    (by fun_prop : Continuous fun p : Rd d × ℝ =>
      Complex.exp (((⟪ζ, p.1⟫ : ℝ) : ℂ) * Complex.I)).measurable.mul
      (Complex.measurable_ofReal.comp (measurable_maternMixJoint t))
  have hint' : Integrable (Function.uncurry fun (y : Rd d) (v : ℝ) =>
      Complex.exp (((⟪ζ, y⟫ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) y : ℝ) : ℂ))
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
    refine Integrable.mono' hint.norm hmeas.aestronglyMeasurable
      (Eventually.of_forall fun p => le_of_eq ?_)
    change ‖Complex.exp (((⟪ζ, p.1⟫ : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-p.2) * heatKernel d (2 * (t ^ 2 * p.2)) p.1 : ℝ) : ℂ)‖ = _
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hG : ∀ y : Rd d, ((maternMix d t y : ℝ) : ℂ) =
      ∫ v in Ioi (0 : ℝ), ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) y : ℝ) : ℂ) :=
    fun y => by rw [maternMix, integral_complex_ofReal]
  unfold fourierPlus
  simp_rw [hG, ← integral_const_mul]
  rw [integral_integral_swap hint']
  have hpt : ∀ v ∈ Ioi (0 : ℝ), ∫ y : Rd d, Complex.exp (((⟪ζ, y⟫ : ℝ) : ℂ) * Complex.I) *
      ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) y : ℝ) : ℂ) =
      ((Real.exp (-v) * Real.exp (-((t ^ 2 * v) * ‖ζ‖ ^ 2)) : ℝ) : ℂ) := by
    intro v hv
    have hf : (fun y : Rd d => Complex.exp (((⟪ζ, y⟫ : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) y : ℝ) : ℂ)) = fun y =>
        ((Real.exp (-v) : ℝ) : ℂ) * (Complex.exp (((⟪ζ, y⟫ : ℝ) : ℂ) * Complex.I) *
          ((heatKernel d (2 * (t ^ 2 * v)) y : ℝ) : ℂ)) := by
      funext y
      push_cast
      ring
    have hv' : 0 < t ^ 2 * v := by have : (0 : ℝ) < v := hv; positivity
    rw [hf, integral_const_mul, integral_heatKernel_fourier hv', Complex.ofReal_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_complex_ofReal]
  congr 1
  have hr : (0 : ℝ) < 1 + t ^ 2 * ‖ζ‖ ^ 2 := by positivity
  have hΓ := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) one_pos hr
  rw [Real.rpow_one, Real.Gamma_one, mul_one, one_div] at hΓ
  rw [← hΓ]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  rw [sub_self, Real.rpow_zero, one_mul, ← Real.exp_add]
  congr 1
  ring

/-! ## The uniqueness of the transform of a nonnegative integrable function -/

theorem charFun_withDensity_eq_fourierPlus {G : Rd d → ℝ} (hG : Integrable G)
    (hG0 : ∀ x, 0 ≤ G x) (ω : Rd d) :
    charFun (volume.withDensity fun x => ENNReal.ofReal (G x)) ω =
      fourierPlus (fun x => (G x : ℂ)) ω := by
  rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul₀
    hG.1.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    fourierPlus]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [ENNReal.toReal_ofReal (hG0 y), Complex.real_smul, real_inner_comm, mul_comm]

/-- Two nonnegative integrable functions with the same transform agree almost everywhere. -/
theorem ae_eq_of_fourierPlus_eq {G G' : Rd d → ℝ} (hG : Integrable G) (hG' : Integrable G')
    (hG0 : ∀ x, 0 ≤ G x) (hG0' : ∀ x, 0 ≤ G' x)
    (h : ∀ ω, fourierPlus (fun x => (G x : ℂ)) ω = fourierPlus (fun x => (G' x : ℂ)) ω) :
    G =ᵐ[volume] G' := by
  haveI := isFiniteMeasure_withDensity_ofReal hG.2
  haveI := isFiniteMeasure_withDensity_ofReal hG'.2
  have hμ : (volume : Measure (Rd d)).withDensity (fun x => ENNReal.ofReal (G x)) =
      volume.withDensity (fun x => ENNReal.ofReal (G' x)) :=
    Measure.ext_of_charFun (funext fun ω => by
      rw [charFun_withDensity_eq_fourierPlus hG hG0, charFun_withDensity_eq_fourierPlus hG' hG0',
        h])
  have hae := (withDensity_eq_iff hG.1.aemeasurable.ennreal_ofReal
    hG'.1.aemeasurable.ennreal_ofReal hG.lintegral_lt_top.ne).1 hμ
  filter_upwards [hae] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hG0 x) (hG0' x)).1 hx

/-! ## The derivative `H = ∂ₖG_t` -/

/-- **`H(x) := ∫₀^∞ e^{-v} ∂ₖg_{2t²v}(x) dv`**, the weak derivative `∂ₖG_t`. -/
noncomputable def maternMixGrad (k : Fin d) (t : ℝ) (x : Rd d) : ℝ :=
  ∫ v in Ioi (0 : ℝ), Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x

theorem measurable_maternGradJoint (k : Fin d) (t : ℝ) :
    Measurable (fun p : Rd d × ℝ => Real.exp (-p.2) * heatGrad k (2 * (t ^ 2 * p.2)) p.1) := by
  have hk : Measurable fun p : Rd d × ℝ => p.1 k :=
    ((EuclideanSpace.proj k).continuous.comp continuous_fst).measurable
  unfold heatGrad heatKernel
  fun_prop

theorem integral_norm_maternGradJoint {t : ℝ} (ht : 0 < t) (k : Fin d) {v : ℝ} (hv : 0 < v) :
    ∫ x : Rd d, ‖Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x‖ =
      (t * Real.sqrt Real.pi)⁻¹ * (Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) := by
  have hs : 0 < 2 * (t ^ 2 * v) := by positivity
  simp_rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rw [integral_const_mul, integral_abs_heatGrad hs,
    show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hv.le, ← Real.sqrt_eq_rpow,
    show 2 * (2 * (t ^ 2 * v)) / Real.pi = (2 * t) ^ 2 * v / Real.pi by ring,
    Real.sqrt_div' _ Real.pi_pos.le, Real.sqrt_mul' _ hv.le, Real.sqrt_sq (by positivity)]
  have hsv : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv.le
  have hsv0 : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  field_simp
  exact hsv

theorem integrable_maternGradJoint {t : ℝ} (ht : 0 < t) (k : Fin d) :
    Integrable (fun p : Rd d × ℝ => Real.exp (-p.2) * heatGrad k (2 * (t ^ 2 * p.2)) p.1)
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
  rw [integrable_prod_iff' (measurable_maternGradJoint k t).aestronglyMeasurable]
  refine ⟨(ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun v (hv : 0 < v) =>
    show Integrable (fun x : Rd d => Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x) volume from
      (integrable_heatGrad (s := 2 * (t ^ 2 * v)) (by positivity) k).const_mul _), ?_⟩
  have hG : IntegrableOn (fun v : ℝ => (t * Real.sqrt Real.pi)⁻¹ *
      (Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1))) (Ioi 0) :=
    (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
  exact hG.congr_fun (fun v (hv : 0 < v) => (integral_norm_maternGradJoint ht k hv).symm)
    measurableSet_Ioi

theorem integrable_maternMixGrad {t : ℝ} (ht : 0 < t) (k : Fin d) :
    Integrable (maternMixGrad (d := d) k t) :=
  (integrable_maternGradJoint ht k).integral_prod_left

/-- **`‖∂ₖG_t‖₁ ≤ 1/t`**: `∫₀^∞ e^{-v} (2/(2πt²v))^{1/2} dv = Γ(1/2)/(t√π) = 1/t`. -/
theorem integral_abs_maternMixGrad_le {t : ℝ} (ht : 0 < t) (k : Fin d) :
    ∫ x, |maternMixGrad (d := d) k t x| ≤ 1 / t := by
  have hJ := integrable_maternGradJoint (d := d) ht k
  calc ∫ x, |maternMixGrad (d := d) k t x|
      ≤ ∫ x, ∫ v in Ioi (0 : ℝ), ‖Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x‖ := by
        refine integral_mono (integrable_maternMixGrad ht k).abs hJ.norm.integral_prod_left
          fun x => ?_
        rw [← Real.norm_eq_abs, maternMixGrad]
        exact norm_integral_le_integral_norm _
    _ = ∫ v in Ioi (0 : ℝ), ∫ x : Rd d, ‖Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x‖ :=
        integral_integral_swap hJ.norm
    _ = ∫ v in Ioi (0 : ℝ), (t * Real.sqrt Real.pi)⁻¹ *
          (Real.exp (-v) * v ^ ((1 / 2 : ℝ) - 1)) :=
        setIntegral_congr_fun measurableSet_Ioi fun v hv => integral_norm_maternGradJoint ht k hv
    _ = 1 / t := by
        rw [integral_const_mul, ← Real.Gamma_eq_integral (by norm_num), Real.Gamma_one_half_eq]
        have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
        field_simp

/-- **`∂ₖG_t = H` weakly**: Fubini in `(x, v)` and Gaussian integration by parts at each `v`. -/
theorem isWeakPartial_maternMix {t : ℝ} (ht : 0 < t) (k : Fin d) :
    IsWeakPartial k (fun x => (maternMix d t x : ℂ)) (fun x => (maternMixGrad k t x : ℂ)) := by
  intro φ hφ
  have hφc : Continuous φ := hφ.differentiable.continuous
  have hψc := hφ.continuous_fderiv_apply (ebasis k)
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφ.2
  obtain ⟨C', hC'⟩ := hψc.bounded_above_of_compact_support (hφ.hasCompactSupport_fderiv_apply _)
  have h0 : Integrable (Function.uncurry fun (x : Rd d) (v : ℝ) =>
      ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x : ℝ) : ℂ) * fderiv ℝ φ x (ebasis k))
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_maternMixJoint ht).ofReal.mul_bdd (hψc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC' p.1)
  have h1 : Integrable (Function.uncurry fun (x : Rd d) (v : ℝ) =>
      ((Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x : ℝ) : ℂ) * φ x)
      ((volume : Measure (Rd d)).prod (volume.restrict (Ioi (0 : ℝ)))) :=
    (integrable_maternGradJoint ht k).ofReal.mul_bdd (hφc.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have hL : ∀ x, ((maternMix d t x : ℝ) : ℂ) * fderiv ℝ φ x (ebasis k) =
      ∫ v in Ioi (0 : ℝ), ((Real.exp (-v) * heatKernel d (2 * (t ^ 2 * v)) x : ℝ) : ℂ) *
        fderiv ℝ φ x (ebasis k) := by
    intro x
    rw [integral_mul_const, maternMix, integral_complex_ofReal]
  have hR : ∀ x, ((maternMixGrad k t x : ℝ) : ℂ) * φ x =
      ∫ v in Ioi (0 : ℝ), ((Real.exp (-v) * heatGrad k (2 * (t ^ 2 * v)) x : ℝ) : ℂ) * φ x := by
    intro x
    rw [integral_mul_const, maternMixGrad, integral_complex_ofReal]
  simp_rw [hL, hR]
  rw [integral_integral_swap h0, integral_integral_swap h1, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) => ?_
  have hs : 0 < 2 * (t ^ 2 * v) := by positivity
  simp only [Complex.ofReal_mul, mul_assoc]
  rw [integral_const_mul, integral_const_mul, integral_heatKernel_mul_fderiv hs k hφ]
  ring

/-! ## Convolution with `f ∈ L²` -/

/-- For `K ∈ L¹` and `ψ` integrable and bounded, `y ↦ ∫ |K(x - y)| |ψ(x)| dx` is in
`L¹ ∩ L^∞`, hence in `L²`. -/
theorem memLp_two_integral_abs_comp_sub_mul {K : Rd d → ℝ} (hK : Integrable K) {ψ : Rd d → ℂ}
    (hψi : Integrable ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) :
    MemLp (fun y => ∫ x, |K (x - y)| * ‖ψ x‖) 2 volume := by
  have hqmp := quasiMeasurePreserving_sub_of_right_invariant (volume : Measure (Rd d)) volume
  have hPm : AEStronglyMeasurable (fun p : Rd d × Rd d => |K (p.1 - p.2)| * ‖ψ p.1‖)
      ((volume : Measure (Rd d)).prod volume) :=
    (hK.1.comp_quasiMeasurePreserving hqmp).norm.mul hψi.1.norm.comp_fst
  have hP : Integrable (fun p : Rd d × Rd d => |K (p.1 - p.2)| * ‖ψ p.1‖)
      ((volume : Measure (Rd d)).prod volume) := by
    rw [integrable_prod_iff hPm]
    refine ⟨Eventually.of_forall fun x =>
      show Integrable (fun y => |K (x - y)| * ‖ψ x‖) volume from
        (hK.abs.comp_sub_left x).mul_const _, ?_⟩
    refine (hψi.norm.const_mul (∫ z, |K z|)).congr (Eventually.of_forall fun x => ?_)
    simp only [norm_mul, Real.norm_eq_abs, abs_abs, abs_norm]
    rw [integral_mul_const, integral_sub_left_eq_self (fun z => |K z|) volume x, mul_comm]
  have hgi : Integrable (fun y => ∫ x, |K (x - y)| * ‖ψ x‖) := hP.integral_prod_right
  have hg0 : ∀ y, 0 ≤ ∫ x, |K (x - y)| * ‖ψ x‖ := fun y =>
    integral_nonneg fun x => mul_nonneg (abs_nonneg _) (norm_nonneg _)
  have hgC : ∀ y, ∫ x, |K (x - y)| * ‖ψ x‖ ≤ C * ∫ z, |K z| := by
    intro y
    have hKy : Integrable fun x => |K (x - y)| := hK.abs.comp_sub_right y
    have hb : ∀ x, ‖‖ψ x‖‖ ≤ C := fun x => by rw [norm_norm]; exact hC x
    have hi1 : Integrable fun x => |K (x - y)| * ‖ψ x‖ :=
      hKy.mul_bdd hψi.1.norm (Eventually.of_forall hb)
    calc ∫ x, |K (x - y)| * ‖ψ x‖ ≤ ∫ x, |K (x - y)| * C :=
          integral_mono hi1 (hKy.mul_const C)
            fun x => mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
      _ = C * ∫ z, |K z| := by
          rw [integral_mul_const, integral_sub_right_eq_self (fun z => |K z|) y, mul_comm]
  rw [memLp_two_iff_integrable_sq hgi.1]
  refine (hgi.const_mul (C * ∫ z, |K z|)).mono' (hgi.1.pow 2) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), sq]
  exact mul_le_mul_of_nonneg_right (hgC y) (hg0 y)

/-- **The integrand of `∫ (K * f) ψ` is integrable on `ℝ^d × ℝ^d`**, for `K ∈ L¹`, `f ∈ L²` and `ψ`
integrable and bounded: `|f| b ≤ |f|² + b²` with `b(y) := ∫ |K(x - y)| |ψ(x)| dx ∈ L²`. -/
theorem integrable_gconvC_integrand {K : Rd d → ℝ} (hK : Integrable K) (f : L2C d)
    {ψ : Rd d → ℂ} (hψi : Integrable ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable (Function.uncurry fun (x y : Rd d) => (K (x - y) : ℂ) * (f : Rd d → ℂ) y * ψ x)
      ((volume : Measure (Rd d)).prod volume) := by
  have hf2 : MemLp (f : Rd d → ℂ) 2 volume := Lp.memLp f
  have hg2 := memLp_two_integral_abs_comp_sub_mul hK hψi hC
  have hqmp := quasiMeasurePreserving_sub_of_right_invariant (volume : Measure (Rd d)) volume
  have hFm : AEStronglyMeasurable
      (Function.uncurry fun (x y : Rd d) => (K (x - y) : ℂ) * (f : Rd d → ℂ) y * ψ x)
      ((volume : Measure (Rd d)).prod volume) :=
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hK.1.comp_quasiMeasurePreserving hqmp)).mul hf2.1.comp_snd).mul hψi.1.comp_fst
  -- `‖f‖ g ≤ ‖f‖² + g²` is integrable
  have hfg : Integrable fun y => ‖(f : Rd d → ℂ) y‖ * ∫ x, |K (x - y)| * ‖ψ x‖ := by
    have h1 := (memLp_two_iff_integrable_sq_norm hf2.1).1 hf2
    have h2 := (memLp_two_iff_integrable_sq hg2.1).1 hg2
    refine (h1.add h2).mono' (hf2.1.norm.mul hg2.1) (Eventually.of_forall fun y => ?_)
    have hg0 : 0 ≤ ∫ x, |K (x - y)| * ‖ψ x‖ :=
      integral_nonneg fun x => mul_nonneg (abs_nonneg _) (norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) hg0), Pi.add_apply]
    nlinarith [two_mul_le_add_sq ‖(f : Rd d → ℂ) y‖ (∫ x, |K (x - y)| * ‖ψ x‖),
      mul_nonneg (norm_nonneg ((f : Rd d → ℂ) y)) hg0]
  rw [integrable_prod_iff' hFm]
  refine ⟨Eventually.of_forall fun y => ?_, ?_⟩
  · have hKy : Integrable (fun x => ((K (x - y) : ℝ) : ℂ)) volume :=
      (hK.comp_sub_right y).ofReal
    have hKfy : Integrable (fun x => ((K (x - y) : ℝ) : ℂ) * (f : Rd d → ℂ) y) volume :=
      hKy.mul_const _
    exact hKfy.mul_bdd hψi.1 (Eventually.of_forall hC)
  · have hnorm : ∀ y, ‖(f : Rd d → ℂ) y‖ * ∫ x, |K (x - y)| * ‖ψ x‖ =
        ∫ x, ‖(K (x - y) : ℂ) * (f : Rd d → ℂ) y * ψ x‖ := by
      intro y
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      ring
    exact hfg.congr (Eventually.of_forall hnorm)

/-- **Fubini for `G * f` against a test integrand**: for `K ∈ L¹`, `f ∈ L²` and `ψ` integrable and
bounded, `∫ (K * f) ψ = ∫ f(y) ∫ K(z) ψ(z + y) dz dy`. -/
theorem integral_gconvC_mul {K : Rd d → ℝ} (hK : Integrable K) (f : L2C d) {ψ : Rd d → ℂ}
    (hψi : Integrable ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) :
    ∫ x, gconvC K f x * ψ x = ∫ y, (f : Rd d → ℂ) y * ∫ z, (K z : ℂ) * ψ (z + y) := by
  have hF := integrable_gconvC_integrand hK f hψi hC
  have hL : ∀ x, gconvC K f x * ψ x = ∫ y, (K (x - y) : ℂ) * (f : Rd d → ℂ) y * ψ x := by
    intro x
    rw [gconvC, integral_mul_const]
  simp_rw [hL]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have h1 : ∀ x, (K (x - y) : ℂ) * (f : Rd d → ℂ) y * ψ x =
      (f : Rd d → ℂ) y * ((K (x - y) : ℂ) * ψ x) := fun x => by ring
  simp_rw [h1]
  rw [integral_const_mul]
  congr 1
  rw [← integral_add_right_eq_self (fun x => (K (x - y) : ℂ) * ψ x) y]
  simp only [add_sub_cancel_right]

/-- `x ↦ (K * f)(x) ψ(x)` is integrable, for `K ∈ L¹`, `f ∈ L²` and `ψ` integrable and bounded. -/
theorem integrable_gconvC_mul {K : Rd d → ℝ} (hK : Integrable K) (f : L2C d) {ψ : Rd d → ℂ}
    (hψi : Integrable ψ) {C : ℝ} (hC : ∀ x, ‖ψ x‖ ≤ C) :
    Integrable fun x => gconvC K f x * ψ x := by
  refine (integrable_gconvC_integrand hK f hψi hC).integral_prod_left.congr
    (Eventually.of_forall fun x => ?_)
  simp only [Function.uncurry_apply_pair]
  rw [gconvC, integral_mul_const]

/-- **`K * f` is locally integrable** for `K ∈ L¹` and `f ∈ L²`. -/
theorem locallyIntegrable_gconvC {K : Rd d → ℝ} (hK : Integrable K) (f : L2C d) :
    LocallyIntegrable (gconvC K f) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  have hψi : Integrable (k.indicator fun _ => (1 : ℂ)) :=
    (integrable_indicator_iff hk.measurableSet).2 (integrableOn_const hk.measure_lt_top.ne)
  have hC : ∀ x, ‖k.indicator (fun _ => (1 : ℂ)) x‖ ≤ 1 := fun x => by
    by_cases hx : x ∈ k <;> simp [hx]
  change IntegrableOn (gconvC K f) k volume
  rw [← integrable_indicator_iff hk.measurableSet]
  refine (integrable_gconvC_mul hK f hψi hC).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ k <;> simp [hx]

/-- **The weak derivative passes through the convolution with `f ∈ L²`**: if `∂ₖK = H` weakly, with
`K, H ∈ L¹`, then `∂ₖ(K * f) = H * f` weakly. -/
theorem isWeakPartial_gconvC {K H : Rd d → ℝ} (hK : Integrable K) (hH : Integrable H) {k : Fin d}
    (hKH : IsWeakPartial k (fun x => (K x : ℂ)) (fun x => (H x : ℂ))) (f : L2C d) :
    IsWeakPartial k (gconvC K f) (gconvC H f) := by
  intro φ hφ
  have hφc : Continuous φ := hφ.differentiable.continuous
  have hψc := hφ.continuous_fderiv_apply (ebasis k)
  obtain ⟨C, hC⟩ := hφc.bounded_above_of_compact_support hφ.2
  obtain ⟨C', hC'⟩ := hψc.bounded_above_of_compact_support (hφ.hasCompactSupport_fderiv_apply _)
  rw [integral_gconvC_mul hK f (hψc.integrable_of_hasCompactSupport
      (hφ.hasCompactSupport_fderiv_apply _)) hC',
    integral_gconvC_mul hH f (hφc.integrable_of_hasCompactSupport hφ.2) hC, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h := hKH _ (hφ.comp_add_right y)
  simp only [fderiv_comp_add_right] at h
  simp only
  rw [h, mul_neg]

/-! ## `prop:matern-hessian`(1) -/

/-- **`prop:matern-hessian`(1)**, the gradient is kernel-side: for `d ≥ 1`, `t > 0` and `G_t` the
density with `Ĝ_t(ω) = (1 + t²|ω|²)⁻¹`, the distributional derivative `∂ₖG_t` is a function in
`L¹(ℝ^d)` with `‖∂ₖG_t‖₁ ≤ 1/t`, and for `f ∈ L²(ℝ^d)` the weak derivative of `u := G_t * f` is
`(∂ₖG_t) * f`. -/
theorem matern_hessian_gradient {t : ℝ} (ht : 0 < t) (G : Rd d → ℝ)
    (hGi : Integrable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (k : Fin d) :
    ∃ H : Rd d → ℝ, Integrable H ∧ ∫ x, |H x| ≤ 1 / t ∧
      IsWeakPartial k (fun x => (G x : ℂ)) (fun x => (H x : ℂ)) ∧
      ∀ f : L2C d, IsWeakPartial k (gconvC G f) (gconvC H f) := by
  have hae : G =ᵐ[volume] maternMix d t :=
    ae_eq_of_fourierPlus_eq hGi (integrable_maternMix ht) hG0 (maternMix_nonneg ht)
      fun ω => by rw [hGhat, fourierPlus_maternMix ht]
  have hHi := integrable_maternMixGrad (d := d) ht k
  have hw : IsWeakPartial k (fun x => (G x : ℂ)) (fun x => (maternMixGrad k t x : ℂ)) := by
    intro φ hφ
    rw [← isWeakPartial_maternMix ht k φ hφ]
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [hx]
  exact ⟨maternMixGrad k t, hHi, integral_abs_maternMixGrad_le ht k, hw,
    fun f => isWeakPartial_gconvC hGi hHi hw f⟩

end Pyramids
