/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.MaternRiesz

/-!
# `prop:matern-hessian-riesz`, clause (4): the traceless Hessian is not a convolution

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:matern-hessian-riesz`. Wave 2, group K,
Q-0281.

Suppose a finite complex measure `κ = κ₀ - κ₁ + i(κ₂ - κ₃)` gives `∂ᵢ∂ⱼu - (δᵢⱼ/d)Δu = κ * f` for
every `f ∈ L²`. For `f = 𝓕⁻¹ψ` with `ψ` a bump function, both sides are read against Schwartz
functions: the left side has the transform `M 𝓕f`, with
`M(ξ) = t⁻²(R_iR_j(-2πξ) + δᵢⱼ/d)(1 - γ_t(ξ))`
(`fourier_traceless_ae`), and the right side `κ̌ 𝓕f` by Fubini (`fourier_ae_cmChar`); bumps positive
on every ball give `M = κ̌` almost everywhere (`tracelessSym_ae_eq_cmChar`). At the scale `λ → ∞`,
`∫ M(λξ)φ(ξ) dξ → t⁻² ∫ (R_iR_j(-2πξ) + δᵢⱼ/d)φ(ξ) dξ` by dominated convergence, while
`∫ κ̌(λξ)φ(ξ) dξ = ∫ (𝓕φ)(λy) κ(dy) → κ{0} ∫ φ`, the transform of a Schwartz function vanishing at
infinity (`traceless_limit_ae`). So `R_iR_j(-2πξ)` is constant almost everywhere, hence at every
point off the origin where it is continuous, which it is not for `d ≥ 2`
(`exists_rieszSymbol_ne`).
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace ENNReal NNReal FourierTransform SchwartzMap

variable {d : ℕ}

/-! ## The transform of a finite measure, in Mathlib's normalisation -/


/-- The transform of `κ₀ - κ₁ + i(κ₂ - κ₃)`. -/
noncomputable def cmChar (κ : Fin 4 → Measure (Rd d)) (ξ : Rd d) : ℂ :=
  mChar (κ 0) ξ - mChar (κ 1) ξ + I * (mChar (κ 2) ξ - mChar (κ 3) ξ)

/-- `e^{-2πi(a + b)} = e^{-2πia} e^{-2πib}`, in the form the Fubini computations meet. -/
theorem cexp_neg_two_pi_add (a b : ℝ) :
    Complex.exp (-2 * (Real.pi : ℂ) * ((a : ℂ) + (b : ℂ)) * I) =
      Complex.exp (-2 * Real.pi * (a : ℂ) * I) * Complex.exp (-2 * Real.pi * (b : ℂ) * I) := by
  rw [← Complex.exp_add]
  ring_nf

theorem norm_mChar_le (μ : Measure (Rd d)) [IsFiniteMeasure μ] (ξ : Rd d) :
    ‖mChar μ ξ‖ ≤ μ.real univ := by
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  have h : ∀ y : Rd d, ‖Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * I)‖ = 1 := fun y =>
    Complex.norm_exp_ofReal_mul_I _
  simp only [h, integral_const, smul_eq_mul, mul_one]


theorem continuous_cmChar (κ : Fin 4 → Measure (Rd d)) (hκ : ∀ k, IsFiniteMeasure (κ k)) :
    Continuous (cmChar κ) := by
  have h := fun k => @continuous_mChar d (κ k) (hκ k)
  unfold cmChar
  fun_prop

/-! ## Convolution with a finite measure against a Schwartz test function -/

/-- If `f = g` a.e., then for a.e. `x`, `∫ f(x - y) μ(dy) = ∫ g(x - y) μ(dy)`. -/
theorem ae_integral_comp_sub_congr {μ : Measure (Rd d)} [SFinite μ] {f g : Rd d → ℂ}
    (hfg : f =ᵐ[volume] g) : ∀ᵐ x ∂volume, ∫ y, f (x - y) ∂μ = ∫ y, g (x - y) ∂μ := by
  have hT := (measurePreserving_sub_prod (volume : Measure (Rd d)) μ).quasiMeasurePreserving
  have h1 : (fun p : Rd d × Rd d => f p.1) =ᵐ[(volume : Measure (Rd d)).prod μ]
      fun p => g p.1 :=
    (Measure.quasiMeasurePreserving_fst).ae_eq_comp hfg
  filter_upwards [Measure.ae_ae_of_ae_prod (hT.ae_eq_comp h1)] with x hx
  exact integral_congr_ae hx

/-- `(x, y) ↦ φ(x - y)` is integrable on `ℝ^d × (ℝ^d, μ)` for `φ ∈ L¹` and `μ` finite. -/
theorem integrable_comp_sub_prod {μ : Measure (Rd d)} [IsFiniteMeasure μ] {φ : Rd d → ℂ}
    (hφ : Integrable φ) :
    Integrable (fun p : Rd d × Rd d => φ (p.1 - p.2)) ((volume : Measure (Rd d)).prod μ) := by
  have hT := measurePreserving_sub_prod (volume : Measure (Rd d)) μ
  have h1 : Integrable (fun p : Rd d × Rd d => φ p.1) ((volume : Measure (Rd d)).prod μ) :=
    hφ.comp_fst μ
  exact (hT.integrable_comp h1.aestronglyMeasurable).2 h1

/-- `∫ (𝓕g)(x) φ(x - y) dx = ∫ g(ξ) e^{-2πi⟨y,ξ⟩} (𝓕φ)(ξ) dξ` for Schwartz `g`, `φ`. -/
theorem integral_fourier_mul_translate (g φ : 𝓢(Rd d, ℂ)) (y : Rd d) :
    ∫ x, 𝓕 g x * φ (x - y) =
      ∫ ξ, g ξ * (Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * I) * 𝓕 φ ξ) := by
  have hF : Integrable (fun p : Rd d × Rd d =>
      Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * I) * g p.2 * φ (p.1 - y))
      ((volume : Measure (Rd d)).prod volume) := by
    have hm : Integrable (fun p : Rd d × Rd d => φ (p.1 - y) * g p.2)
        ((volume : Measure (Rd d)).prod volume) :=
      (φ.integrable.comp_sub_right y).mul_prod g.integrable
    refine hm.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous fun p : Rd d × Rd d =>
        Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * I) * g p.2 * φ (p.1 - y)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [mul_comm]
  have hL : ∀ x, 𝓕 g x * φ (x - y) =
      ∫ ξ, Complex.exp (↑(-2 * Real.pi * ⟪ξ, x⟫) * I) * g ξ * φ (x - y) := by
    intro x
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', integral_mul_const]
    simp only [smul_eq_mul]
  simp_rw [hL]
  rw [integral_integral_swap (f := fun (x ξ : Rd d) =>
    Complex.exp (↑(-2 * Real.pi * ⟪ξ, x⟫) * I) * g ξ * φ (x - y)) hF]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [SchwartzMap.fourier_coe, Real.fourier_eq', ← integral_const_mul, ← integral_const_mul,
    ← integral_add_right_eq_self _ y]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [smul_eq_mul, add_sub_cancel_right]
  rw [inner_add_right, real_inner_comm z ξ, real_inner_comm y ξ]
  push_cast
  rw [cexp_neg_two_pi_add]
  ring

/-- **The transform of `μ * φ` against a Schwartz test function**:
`∫ (𝓕g)(x) ∫ φ(x - y) μ(dy) dx = ∫ g(ξ) μ̌(ξ) 𝓕φ(ξ) dξ`. -/
theorem integral_fourier_mul_conv (μ : Measure (Rd d)) [IsFiniteMeasure μ] (g φ : 𝓢(Rd d, ℂ)) :
    ∫ x, 𝓕 g x * ∫ y, φ (x - y) ∂μ = ∫ ξ, g ξ * (mChar μ ξ * 𝓕 φ ξ) := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖𝓕 g x‖ ≤ C :=
    ⟨_, fun x => SchwartzMap.norm_le_seminorm ℂ (𝓕 g) x⟩
  have h1 : Integrable (Function.uncurry fun (x y : Rd d) => 𝓕 g x * φ (x - y))
      ((volume : Measure (Rd d)).prod μ) :=
    (integrable_comp_sub_prod φ.integrable).bdd_mul
      ((𝓕 g).continuous.comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hC p.1)
  have h2 : Integrable (fun p : Rd d × Rd d =>
      g p.1 * (Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * I) * 𝓕 φ p.1))
      ((volume : Measure (Rd d)).prod μ) := by
    have hm : Integrable (fun p : Rd d × Rd d => g p.1 * 𝓕 φ p.1)
        ((volume : Measure (Rd d)).prod μ) :=
      (g.integrable.mul_bdd (𝓕 φ).continuous.aestronglyMeasurable
        (Eventually.of_forall fun ξ => SchwartzMap.norm_le_seminorm ℂ (𝓕 φ) ξ)).comp_fst μ
    refine hm.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (by fun_prop : Continuous fun p : Rd d × Rd d =>
        g p.1 * (Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1⟫) * I) * 𝓕 φ p.1)).aestronglyMeasurable
    · simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_rfl
  calc ∫ x, 𝓕 g x * ∫ y, φ (x - y) ∂μ = ∫ x, ∫ y, 𝓕 g x * φ (x - y) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        exact (integral_const_mul _ _).symm
    _ = ∫ y, ∫ x, 𝓕 g x * φ (x - y) ∂volume ∂μ := integral_integral_swap h1
    _ = ∫ y, ∫ ξ, g ξ * (Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * I) * 𝓕 φ ξ) ∂volume ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        exact integral_fourier_mul_translate g φ y
    _ = ∫ ξ, ∫ y, g ξ * (Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * I) * 𝓕 φ ξ) ∂μ ∂volume :=
        (integral_integral_swap (f := fun (ξ y : Rd d) =>
          g ξ * (Complex.exp (↑(-2 * Real.pi * ⟪y, ξ⟫) * I) * 𝓕 φ ξ)) h2).symm
    _ = ∫ ξ, g ξ * (mChar μ ξ * 𝓕 φ ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [mChar, ← integral_mul_const, ← integral_const_mul]

/-- `x ↦ ∫ φ(x - y) μ(dy)` is integrable for `φ ∈ L¹` and `μ` finite. -/
theorem integrable_integral_comp_sub {μ : Measure (Rd d)} [IsFiniteMeasure μ] {φ : Rd d → ℂ}
    (hφ : Integrable φ) : Integrable (fun x => ∫ y, φ (x - y) ∂μ) volume :=
  (integrable_comp_sub_prod (μ := μ) hφ).integral_prod_left

/-- **The transform of `κ * φ` for a finite complex measure `κ` and a Schwartz `φ`**: if `Z ∈ L²`
equals `κ * φ` almost everywhere, then `𝓕Z = κ̌ 𝓕φ` almost everywhere. -/
theorem fourier_ae_cmChar (κ : Fin 4 → Measure (Rd d)) (hκ : ∀ k, IsFiniteMeasure (κ k))
    (φ : 𝓢(Rd d, ℂ)) (Z : L2C d)
    (hZ : (Z : Rd d → ℂ) =ᵐ[volume] cmConv κ ((φ.toLp 2 : L2C d) : Rd d → ℂ)) :
    ((𝓕 Z : L2C d) : Rd d → ℂ) =ᵐ[volume] fun ξ => cmChar κ ξ * 𝓕 φ ξ := by
  have hφae : ((φ.toLp 2 : L2C d) : Rd d → ℂ) =ᵐ[volume] φ := φ.coeFn_toLp 2 volume
  have hc : ∀ k, ∀ᵐ x ∂volume, ∫ y, ((φ.toLp 2 : L2C d) : Rd d → ℂ) (x - y) ∂(κ k) =
      ∫ y, φ (x - y) ∂(κ k) := fun k => by
    haveI := hκ k
    exact ae_integral_comp_sub_congr hφae
  have hZ' : (Z : Rd d → ℂ) =ᵐ[volume] cmConv κ φ := by
    filter_upwards [hZ, hc 0, hc 1, hc 2, hc 3] with x h h0 h1 h2 h3
    rw [h, cmConv, cmConv, h0, h1, h2, h3]
  set Φ : Fin 4 → Rd d → ℂ := fun k x => ∫ y, φ (x - y) ∂(κ k) with hΦ
  have hΦi : ∀ k, Integrable (Φ k) volume := fun k => by
    haveI := hκ k
    exact integrable_integral_comp_sub φ.integrable
  refine ae_eq_of_integral_schwartz_mul ((Lp.memLp _).locallyIntegrable (by norm_num))
    ((continuous_cmChar κ hκ).mul (𝓕 φ).continuous).locallyIntegrable fun g => ?_
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖𝓕 g x‖ ≤ C :=
    ⟨_, fun x => SchwartzMap.norm_le_seminorm ℂ (𝓕 g) x⟩
  set A : Fin 4 → Rd d → ℂ := fun k x => 𝓕 g x * Φ k x with hA
  set B : Fin 4 → Rd d → ℂ := fun k ξ => g ξ * (mChar (κ k) ξ * 𝓕 φ ξ) with hB
  have hgΦ : ∀ k, Integrable (A k) volume := fun k =>
    (hΦi k).bdd_mul (𝓕 g).continuous.aestronglyMeasurable (Eventually.of_forall hC)
  have hgM : ∀ k, Integrable (B k) volume := by
    intro k
    haveI := hκ k
    refine g.integrable.mul_bdd
      ((continuous_mChar (κ k)).mul (𝓕 φ).continuous).aestronglyMeasurable
      (c := (κ k).real univ * SchwartzMap.seminorm ℂ 0 0 (𝓕 φ)) (Eventually.of_forall fun ξ => ?_)
    rw [norm_mul]
    exact mul_le_mul (norm_mChar_le _ ξ) (SchwartzMap.norm_le_seminorm ℂ _ ξ) (norm_nonneg _)
      measureReal_nonneg
  have hconv : ∀ k, ∫ x, A k x = ∫ ξ, B k ξ := fun k => by
    haveI := hκ k
    exact integral_fourier_mul_conv (κ k) g φ
  calc ∫ ξ, g ξ * ((𝓕 Z : L2C d) : Rd d → ℂ) ξ
      = ∫ x, 𝓕 g x * (Z : Rd d → ℂ) x := by
        have h := (integral_fourier_smul_L2 Z g).symm
        simpa only [smul_eq_mul] using h
    _ = ∫ x, (A 0 x - A 1 x) + I * (A 2 x - A 3 x) := by
        refine integral_congr_ae ?_
        filter_upwards [hZ'] with x hx
        rw [hx, cmConv]
        simp only [hA, hΦ]
        ring
    _ = ((∫ x, A 0 x) - ∫ x, A 1 x) + I * ((∫ x, A 2 x) - ∫ x, A 3 x) := by
        rw [integral_add (f := fun x => A 0 x - A 1 x) (g := fun x => I * (A 2 x - A 3 x))
            ((hgΦ 0).sub (hgΦ 1)) (((hgΦ 2).sub (hgΦ 3)).const_mul I),
          integral_sub (hgΦ 0) (hgΦ 1), integral_const_mul, integral_sub (hgΦ 2) (hgΦ 3)]
    _ = ((∫ ξ, B 0 ξ) - ∫ ξ, B 1 ξ) + I * ((∫ ξ, B 2 ξ) - ∫ ξ, B 3 ξ) := by
        rw [hconv 0, hconv 1, hconv 2, hconv 3]
    _ = ∫ ξ, (B 0 ξ - B 1 ξ) + I * (B 2 ξ - B 3 ξ) := by
        rw [integral_add (f := fun ξ => B 0 ξ - B 1 ξ) (g := fun ξ => I * (B 2 ξ - B 3 ξ))
            ((hgM 0).sub (hgM 1)) (((hgM 2).sub (hgM 3)).const_mul I),
          integral_sub (hgM 0) (hgM 1), integral_const_mul, integral_sub (hgM 2) (hgM 3)]
    _ = ∫ ξ, g ξ * (cmChar κ ξ * 𝓕 φ ξ) := by
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only [hB, cmChar]
        ring

/-! ## The traceless part read on the transform -/

/-- **`M(ξ) := t⁻²(R_iR_j(-2πξ) + δᵢⱼ/d)(1 - γ_t(ξ))`**, the multiplier of the traceless part of the
Hessian in Mathlib's normalisation. -/
noncomputable def tracelessSym (t : ℝ) (i j : Fin d) (ξ : Rd d) : ℂ :=
  ((t : ℂ) ^ 2)⁻¹ * (rieszSymbol i j ((-(2 * Real.pi)) • ξ) + if i = j then ((d : ℂ))⁻¹ else 0) *
    (1 - maternSym t ξ)

/-- The transform of `∂ᵢ∂ⱼu - (δᵢⱼ/d)Δu` is `M 𝓕f`, for every family of weak second derivatives. -/
theorem fourier_traceless_ae {t : ℝ} (ht : 0 < t) {G : Rd d → ℝ} (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (f : L2C d) (v : Fin d → Fin d → L2C d)
    (hv : ∀ a b, IsWeakPartial2 a b (gconvC G f) (v a b)) (i j : Fin d) :
    ((𝓕 (v i j - (if i = j then ((d : ℂ))⁻¹ else 0) • ∑ k, v k k) : L2C d) : Rd d → ℂ)
      =ᵐ[volume] fun ξ => tracelessSym t i j ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ := by
  obtain ⟨W, -, -, -, -, h2u⟩ := matern_riesz_core ht hGi hGhat f
  set c : ℂ := if i = j then ((d : ℂ))⁻¹ else 0 with hc
  rw [sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
    FourierTransform.fourier_smul, FourierTransform.fourier_sum]
  filter_upwards [Lp.coeFn_add (𝓕 (v i j) : L2C d) (-(c • ∑ k, (𝓕 (v k k) : L2C d))),
    Lp.coeFn_neg (c • ∑ k, (𝓕 (v k k) : L2C d)),
    Lp.coeFn_smul c (∑ k, (𝓕 (v k k) : L2C d)),
    Lp.coeFn_fun_finsetSum Finset.univ fun k => (𝓕 (v k k) : L2C d),
    ae_all_iff.2 fun k => h2u k k (v k k) (hv k k), h2u i j (v i j) (hv i j)]
    with ξ e2 e3 e4 e5 e6 e7
  rw [e2, Pi.add_apply, e3, Pi.neg_apply, e4, Pi.smul_apply, e5, e7, smul_eq_mul]
  simp_rw [e6]
  rw [sum_dSym_sq_mul t ht.ne', tracelessSym]
  have hR := riesz_mul_eq t i j ξ (((𝓕 f : L2C d) : Rd d → ℂ) ξ)
  have hT : ((t : ℂ) ^ 2) * ((t : ℂ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast ht.ne'))
  push_cast at hR ⊢
  linear_combination (((t : ℂ) ^ 2)⁻¹) * hR -
    (dSym i ξ * dSym j ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ) * hT

/-- A Schwartz function with no zero on the ball `B(0, n + 1)`. -/
theorem exists_schwartz_ne_zero_ball (n : ℕ) :
    ∃ ψ : 𝓢(Rd d, ℂ), ∀ ξ ∈ Metric.ball (0 : Rd d) (n + 1), ψ ξ ≠ 0 := by
  let b : ContDiffBump (0 : Rd d) := ⟨n + 1, n + 2, by positivity, by linarith⟩
  have hT : IsTestFn fun x => ((b x : ℝ) : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp b.contDiff, b.hasCompactSupport.comp_left Complex.ofReal_zero⟩
  refine ⟨hT.toSchwartz, fun ξ hξ => ?_⟩
  simp only [IsTestFn.toSchwartz_apply, ne_eq, Complex.ofReal_eq_zero]
  exact (b.pos_of_mem_ball (Metric.ball_subset_ball (show (n : ℝ) + 1 ≤ b.rOut by
    change (n : ℝ) + 1 ≤ n + 2
    linarith) hξ)).ne'

theorem ae_eq_of_ae_eq_on_balls {a b : Rd d → ℂ}
    (h : ∀ n : ℕ, ∀ᵐ ξ ∂volume, ξ ∈ Metric.ball (0 : Rd d) (n + 1) → a ξ = b ξ) :
    a =ᵐ[volume] b := by
  filter_upwards [ae_all_iff.2 h] with ξ hξ
  obtain ⟨n, hn⟩ := exists_nat_gt ‖ξ‖
  exact hξ n (by rw [Metric.mem_ball, dist_zero_right]; linarith)

/-- **A finite complex measure acting as the traceless part has the transform `M`**: if
`∂ᵢ∂ⱼu - (δᵢⱼ/d)Δu = κ * f` for every `f ∈ L²`, then `κ̌ = M` almost everywhere. -/
theorem tracelessSym_ae_eq_cmChar {t : ℝ} (ht : 0 < t) {G : Rd d → ℝ} (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (i j : Fin d) (κ : Fin 4 → Measure (Rd d)) (hκ : ∀ k, IsFiniteMeasure (κ k))
    (H : ∀ (f : L2C d) (v : Fin d → Fin d → L2C d),
        (∀ a b, IsWeakPartial2 a b (gconvC G f) (v a b)) →
        ∀ᵐ x ∂volume, ((v i j : Rd d → ℂ) x -
            (if i = j then ((d : ℂ))⁻¹ else 0) * ∑ k, (v k k : Rd d → ℂ) x) =
          cmConv κ (f : Rd d → ℂ) x) :
    tracelessSym t i j =ᵐ[volume] cmChar κ := by
  refine ae_eq_of_ae_eq_on_balls fun n => ?_
  obtain ⟨ψ, hψ⟩ := exists_schwartz_ne_zero_ball (d := d) n
  set φ : 𝓢(Rd d, ℂ) := 𝓕⁻ ψ with hφ
  set f : L2C d := φ.toLp 2 with hf
  obtain ⟨W, -, -, -, h2, -⟩ := matern_riesz_core ht hGi hGhat f
  choose v hv using h2
  set c : ℂ := if i = j then ((d : ℂ))⁻¹ else 0 with hc
  have hZ : ((v i j - c • ∑ k, v k k : L2C d) : Rd d → ℂ) =ᵐ[volume]
      cmConv κ ((φ.toLp 2 : L2C d) : Rd d → ℂ) := by
    filter_upwards [Lp.coeFn_sub (v i j) (c • ∑ k, v k k), Lp.coeFn_smul c (∑ k, v k k),
      Lp.coeFn_fun_finsetSum Finset.univ fun k => v k k, H f v hv] with x e1 e2 e3 e4
    rw [e1, Pi.sub_apply, e2, Pi.smul_apply, e3, smul_eq_mul, ← e4]
  have h1 := fourier_traceless_ae ht hGi hGhat f v hv i j
  have h2 := fourier_ae_cmChar κ hκ φ _ hZ
  have h3 : ((𝓕 f : L2C d) : Rd d → ℂ) =ᵐ[volume] ψ := by
    rw [hf, SchwartzMap.toLp_fourier_eq, hφ, FourierTransform.fourier_fourierInv_eq]
    exact ψ.coeFn_toLp 2 volume
  have h4 : (𝓕 φ : 𝓢(Rd d, ℂ)) = ψ := FourierTransform.fourier_fourierInv_eq ψ
  filter_upwards [h1, h2, h3] with ξ e1 e2 e3 hξ
  have e := e1.symm.trans e2
  rw [e3, h4] at e
  exact mul_right_cancel₀ (hψ ξ hξ) e

/-! ## The scaling limit `λ → ∞` -/

theorem measurable_rieszSymbol (i j : Fin d) : Measurable (rieszSymbol (d := d) i j) := by
  unfold rieszSymbol
  have hi : Measurable fun ω : Rd d => ω i := (EuclideanSpace.proj i).continuous.measurable
  have hj : Measurable fun ω : Rd d => ω j := (EuclideanSpace.proj j).continuous.measurable
  exact Complex.measurable_ofReal.comp (((hi.mul hj).neg).div (measurable_norm.pow_const 2))

theorem norm_rieszSymbol_le (i j : Fin d) (ω : Rd d) : ‖rieszSymbol i j ω‖ ≤ 1 := by
  rw [rieszSymbol, Complex.norm_real, Real.norm_eq_abs]
  rcases eq_or_ne ‖ω‖ 0 with h | h
  · simp [h]
  · rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ‖ω‖ ^ 2),
      div_le_one (by positivity), abs_mul, sq]
    exact mul_le_mul (abs_coord_le_norm ω i) (abs_coord_le_norm ω j) (abs_nonneg _)
      (norm_nonneg _)

theorem norm_one_sub_maternSym_le (t : ℝ) (ξ : Rd d) : ‖1 - maternSym t ξ‖ ≤ 1 := by
  rw [maternSym_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  have h0 : 0 < (1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by positivity
  have hq : 0 ≤ (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2 := by positivity
  have h1 : (1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [abs_of_nonneg (by linarith)]
  linarith

theorem norm_kron_le (hd : 1 ≤ d) (i j : Fin d) :
    ‖(if i = j then ((d : ℂ))⁻¹ else 0)‖ ≤ 1 := by
  split_ifs
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hd)
  · simp

theorem norm_tracelessSym_le (hd : 1 ≤ d) (t : ℝ) (i j : Fin d) (ξ : Rd d) :
    ‖tracelessSym t i j ξ‖ ≤ ‖((t : ℂ) ^ 2)⁻¹‖ * 2 := by
  rw [tracelessSym, norm_mul, norm_mul]
  have hr := norm_rieszSymbol_le i j ((-(2 * Real.pi)) • ξ)
  have hk := norm_kron_le hd i j
  have h1 : ‖rieszSymbol i j ((-(2 * Real.pi)) • ξ) + (if i = j then ((d : ℂ))⁻¹ else 0)‖ ≤ 2 :=
    (norm_add_le _ _).trans (by linarith)
  have h2 := norm_one_sub_maternSym_le t ξ
  calc ‖((t : ℂ) ^ 2)⁻¹‖ * ‖rieszSymbol i j ((-(2 * Real.pi)) • ξ) +
        (if i = j then ((d : ℂ))⁻¹ else 0)‖ * ‖1 - maternSym t ξ‖
      ≤ ‖((t : ℂ) ^ 2)⁻¹‖ * 2 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2 (norm_nonneg _)
          (by positivity)
    _ = ‖((t : ℂ) ^ 2)⁻¹‖ * 2 := mul_one _

theorem measurable_tracelessSym (t : ℝ) (i j : Fin d) :
    Measurable (tracelessSym (d := d) t i j) := by
  unfold tracelessSym
  have h := (measurable_rieszSymbol (d := d) i j).comp (measurable_const_smul (-(2 * Real.pi)))
  have h2 := (continuous_maternSym (d := d) t).measurable
  exact ((measurable_const.mul (h.add measurable_const)).mul (measurable_const.sub h2))

theorem tendsto_natCast_add_one_atTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
  tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop

/-- `γ_t(λξ) → 0` as `λ → ∞`, for `ξ ≠ 0`. -/
theorem tendsto_maternSym_smul {t : ℝ} (ht : t ≠ 0) {ξ : Rd d} (hξ : ξ ≠ 0) :
    Tendsto (fun n : ℕ => maternSym t (((n : ℝ) + 1) • ξ)) atTop (𝓝 0) := by
  have ha : 0 < (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2 := by
    have := norm_pos_iff.2 hξ
    have : 2 * Real.pi * t ≠ 0 := by have := Real.pi_pos; positivity
    positivity
  have h1 : Tendsto (fun n : ℕ => 1 + (2 * Real.pi * t) ^ 2 * ‖((n : ℝ) + 1) • ξ‖ ^ 2) atTop
      atTop := by
    have h := ((tendsto_pow_atTop two_ne_zero).comp
      tendsto_natCast_add_one_atTop).const_mul_atTop ha
    refine tendsto_atTop_add_const_left _ 1 (h.congr fun n => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    simp only [Function.comp_apply]
    ring
  have h2 := (tendsto_inv_atTop_zero.comp h1)
  have h3 := (Complex.continuous_ofReal.tendsto 0).comp h2
  rw [Complex.ofReal_zero] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp_apply, maternSym_eq]

/-- **The left-hand limit**: `∫ M(λξ) φ(ξ) dξ → t⁻² ∫ (R_iR_j(-2πξ) + δᵢⱼ/d) φ(ξ) dξ`. -/
theorem tendsto_integral_tracelessSym (hd : 1 ≤ d) {t : ℝ} (ht : t ≠ 0) (i j : Fin d)
    {φ : Rd d → ℂ} (hφ : Integrable φ) :
    Tendsto (fun n : ℕ => ∫ ξ, tracelessSym t i j (((n : ℝ) + 1) • ξ) * φ ξ) atTop
      (𝓝 (∫ ξ, ((t : ℂ) ^ 2)⁻¹ *
        (rieszSymbol i j ((-(2 * Real.pi)) • ξ) + (if i = j then ((d : ℂ))⁻¹ else 0)) * φ ξ)) := by
  refine tendsto_integral_of_dominated_convergence (fun ξ => ‖((t : ℂ) ^ 2)⁻¹‖ * 2 * ‖φ ξ‖)
    (fun n => ?_) (hφ.norm.const_mul _) (fun n => Eventually.of_forall fun ξ => ?_) ?_
  · exact (((measurable_tracelessSym t i j).comp
      (measurable_const_smul _)).aestronglyMeasurable).mul
      hφ.1
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (norm_tracelessSym_le hd t i j _) (norm_nonneg _)
  · have hne : ∀ᵐ ξ ∂(volume : Measure (Rd d)), ξ ≠ 0 := by
      haveI : Nontrivial (Rd d) := ⟨⟨ebasis ⟨0, by omega⟩, 0, fun h => by
        simpa [ebasis] using congrArg (fun v : Rd d => v ⟨0, by omega⟩) h⟩⟩
      have : (volume : Measure (Rd d)) {0} = 0 := measure_singleton 0
      filter_upwards [compl_mem_ae_iff.2 this] with ξ hξ
      simpa using hξ
    filter_upwards [hne] with ξ hξ
    have hR : ∀ n : ℕ, rieszSymbol i j ((-(2 * Real.pi)) • (((n : ℝ) + 1) • ξ)) =
        rieszSymbol i j ((-(2 * Real.pi)) • ξ) := fun n => by
      rw [smul_comm, rieszSymbol_smul_of_ne i j (by positivity)]
    have h := ((tendsto_maternSym_smul ht hξ).const_sub 1).const_mul (((t : ℂ) ^ 2)⁻¹ *
      (rieszSymbol i j ((-(2 * Real.pi)) • ξ) + (if i = j then ((d : ℂ))⁻¹ else 0)))
    rw [sub_zero, mul_one] at h
    refine (h.mul_const (φ ξ)).congr fun n => ?_
    simp only [tracelessSym, hR]


/-- **Riemann–Lebesgue at the scale `λ → ∞`**: `∫ (𝓕Φ)(λy) μ(dy) → μ{0} 𝓕Φ(0)`. -/
theorem tendsto_integral_fourier_smul (μ : Measure (Rd d)) [IsFiniteMeasure μ]
    (Φ : 𝓢(Rd d, ℂ)) :
    Tendsto (fun n : ℕ => ∫ y, 𝓕 Φ (((n : ℝ) + 1) • y) ∂μ) atTop
      (𝓝 ((μ.real {0} : ℂ) * 𝓕 Φ 0)) := by
  have hlim : ∀ y, Tendsto (fun n : ℕ => 𝓕 Φ (((n : ℝ) + 1) • y)) atTop
      (𝓝 (({0} : Set (Rd d)).indicator (fun _ => 𝓕 Φ 0) y)) := by
    intro y
    by_cases hy : y = 0
    · subst hy
      simp only [smul_zero, Set.indicator_of_mem (Set.mem_singleton (0 : Rd d))]
      exact tendsto_const_nhds
    · rw [Set.indicator_of_notMem (by simpa using hy)]
      have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) • y) atTop (cocompact (Rd d)) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine (tendsto_natCast_add_one_atTop.atTop_mul_const (norm_pos_iff.2 hy)).congr
          fun n => ?_
        simp only [norm_smul, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]
      exact (𝓕 Φ).tendsto_cocompact.comp h1
  have h := tendsto_integral_of_dominated_convergence (μ := μ)
    (fun _ => SchwartzMap.seminorm ℂ 0 0 (𝓕 Φ))
    (fun n => ((𝓕 Φ).continuous.comp (continuous_const_smul _)).aestronglyMeasurable)
    (integrable_const _)
    (fun n => Eventually.of_forall fun y => SchwartzMap.norm_le_seminorm ℂ _ _)
    (Eventually.of_forall hlim)
  rwa [integral_indicator (measurableSet_singleton 0), setIntegral_const, Complex.real_smul] at h

/-- **`c'(κ) := κ₀{0} - κ₁{0} + i(κ₂{0} - κ₃{0})`**, the atom of `κ` at the origin. -/
noncomputable def cmAtom (κ : Fin 4 → Measure (Rd d)) : ℂ :=
  ((κ 0).real {0} : ℂ) - ((κ 1).real {0} : ℂ) + I * (((κ 2).real {0} : ℂ) - ((κ 3).real {0} : ℂ))

/-- **The right-hand limit**: `∫ κ̌(λξ) Φ(ξ) dξ → κ{0} 𝓕Φ(0)`. -/
theorem tendsto_integral_cmChar (κ : Fin 4 → Measure (Rd d)) (hκ : ∀ k, IsFiniteMeasure (κ k))
    (Φ : 𝓢(Rd d, ℂ)) :
    Tendsto (fun n : ℕ => ∫ ξ, cmChar κ (((n : ℝ) + 1) • ξ) * Φ ξ) atTop
      (𝓝 (cmAtom κ * 𝓕 Φ 0)) := by
  set m : Fin 4 → ℝ → Rd d → ℂ := fun k r ξ => mChar (κ k) (r • ξ) * Φ ξ with hm
  have hint : ∀ k r, Integrable (m k r) volume := by
    intro k r
    haveI := hκ k
    exact Φ.integrable.bdd_mul
      (((continuous_mChar (κ k)).comp (continuous_const_smul r)).aestronglyMeasurable)
      (c := (κ k).real univ) (Eventually.of_forall fun ξ => norm_mChar_le _ _)
  have hlim : ∀ k, Tendsto (fun n : ℕ => ∫ ξ, m k ((n : ℝ) + 1) ξ) atTop
      (𝓝 (((κ k).real {0} : ℂ) * 𝓕 Φ 0)) := by
    intro k
    haveI := hκ k
    refine (tendsto_integral_fourier_smul (κ k) Φ).congr fun n => ?_
    exact (integral_mChar_smul_mul (κ k) Φ _).symm
  have hsplit : ∀ n : ℕ, ∫ ξ, cmChar κ (((n : ℝ) + 1) • ξ) * Φ ξ =
      ((∫ ξ, m 0 ((n : ℝ) + 1) ξ) - ∫ ξ, m 1 ((n : ℝ) + 1) ξ) +
        I * ((∫ ξ, m 2 ((n : ℝ) + 1) ξ) - ∫ ξ, m 3 ((n : ℝ) + 1) ξ) := by
    intro n
    set r : ℝ := (n : ℝ) + 1
    have e : (fun ξ => cmChar κ (r • ξ) * Φ ξ) =
        fun ξ => (m 0 r ξ - m 1 r ξ) + I * (m 2 r ξ - m 3 r ξ) := by
      funext ξ
      simp only [hm, cmChar]
      ring
    rw [e, integral_add (f := fun ξ => m 0 r ξ - m 1 r ξ) (g := fun ξ => I * (m 2 r ξ - m 3 r ξ))
        ((hint 0 r).sub (hint 1 r)) (((hint 2 r).sub (hint 3 r)).const_mul I),
      integral_sub (hint 0 r) (hint 1 r), integral_const_mul, integral_sub (hint 2 r) (hint 3 r)]
  have h := ((hlim 0).sub (hlim 1)).add (((hlim 2).sub (hlim 3)).const_mul I)
  refine (h.congr fun n => (hsplit n).symm).trans (le_of_eq ?_)
  rw [cmAtom]
  congr 1
  ring

/-- **The scaling limit forces the traceless multiplier to be constant**: if `M = κ̌` almost
everywhere, then `t⁻²(R_iR_j(-2πξ) + δᵢⱼ/d) = κ{0}` almost everywhere. -/
theorem traceless_limit_ae (hd : 1 ≤ d) {t : ℝ} (ht : t ≠ 0) (i j : Fin d)
    (κ : Fin 4 → Measure (Rd d)) (hκ : ∀ k, IsFiniteMeasure (κ k))
    (hMK : tracelessSym t i j =ᵐ[volume] cmChar κ) :
    (fun ξ => ((t : ℂ) ^ 2)⁻¹ * (rieszSymbol i j ((-(2 * Real.pi)) • ξ) +
      (if i = j then ((d : ℂ))⁻¹ else 0)) - cmAtom κ) =ᵐ[volume] 0 := by
  set h0 : Rd d → ℂ := fun ξ => ((t : ℂ) ^ 2)⁻¹ * (rieszSymbol i j ((-(2 * Real.pi)) • ξ) +
      (if i = j then ((d : ℂ))⁻¹ else 0)) with hh0
  have hm : Measurable h0 := measurable_const.mul
    (((measurable_rieszSymbol i j).comp (measurable_const_smul _)).add measurable_const)
  have hb0 : ∀ ξ, ‖h0 ξ‖ ≤ ‖((t : ℂ) ^ 2)⁻¹‖ * 2 := by
    intro ξ
    rw [hh0, norm_mul]
    have hr := norm_rieszSymbol_le i j ((-(2 * Real.pi)) • ξ)
    have hk := norm_kron_le hd i j
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (by linarith)) (norm_nonneg _)
  have hloc : LocallyIntegrable (fun ξ => h0 ξ - cmAtom κ) volume :=
    (memLp_top_of_bound (hm.sub measurable_const).aestronglyMeasurable
      (‖((t : ℂ) ^ 2)⁻¹‖ * 2 + ‖cmAtom κ‖) (Eventually.of_forall fun ξ =>
        (norm_sub_le _ _).trans (by linarith [hb0 ξ]))).locallyIntegrable le_top
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgs => ?_
  have hT : IsTestFn fun x => (g x : ℂ) :=
    ⟨Complex.ofRealCLM.contDiff.comp hg, hgs.comp_left Complex.ofReal_zero⟩
  set Φ := hT.toSchwartz with hΦ
  have hL := tendsto_integral_tracelessSym hd ht i j Φ.integrable
  have hR := tendsto_integral_cmChar κ hκ Φ
  have heq : ∀ n : ℕ, ∫ ξ, tracelessSym t i j (((n : ℝ) + 1) • ξ) * Φ ξ =
      ∫ ξ, cmChar κ (((n : ℝ) + 1) • ξ) * Φ ξ := by
    intro n
    have hq := Measure.quasiMeasurePreserving_smul (volume : Measure (Rd d))
      (r := (n : ℝ) + 1) (by positivity)
    refine integral_congr_ae ?_
    filter_upwards [hq.ae_eq_comp hMK] with ξ hξ
    simp only [Function.comp_apply] at hξ
    rw [hξ]
  have hlim := tendsto_nhds_unique (hL.congr heq) hR
  have hF0 : 𝓕 Φ 0 = ∫ ξ, Φ ξ := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq']
    simp
  have i1 : Integrable (fun x => h0 x * Φ x) volume :=
    Φ.integrable.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hb0)
  have i2 : Integrable (fun x => Φ x * cmAtom κ) volume := Φ.integrable.mul_const _
  calc ∫ x, g x • (h0 x - cmAtom κ)
      = ∫ x, (h0 x * Φ x - Φ x * cmAtom κ) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [hΦ, IsTestFn.toSchwartz_apply, Complex.real_smul]
        ring
    _ = 0 := by
        rw [integral_sub i1 i2, integral_mul_const, ← hF0]
        simp only [hh0] at hlim ⊢
        rw [hlim]
        ring

/-! ## The traceless part is not a convolution -/

theorem eq_zero_of_ae_eq_zero_of_continuousAt {h : Rd d → ℂ} (hae : h =ᵐ[volume] 0) {p : Rd d}
    (hp : ContinuousAt h p) : h p = 0 := by
  by_contra hne
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hp.eventually_ne hne)
  have hnull : (volume : Measure (Rd d)) {x | h x ≠ 0} = 0 := by
    have := ae_iff.1 hae
    simpa using this
  exact (Metric.measure_ball_pos volume p hε).ne'
    (measure_mono_null (fun x hx => hball x hx) hnull)

theorem continuousAt_rieszSymbol (i j : Fin d) {ω : Rd d} (hω : ω ≠ 0) :
    ContinuousAt (rieszSymbol i j) ω := by
  have hn : ‖ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hω)
  have hi : Continuous fun ω : Rd d => ω i := (EuclideanSpace.proj i).continuous
  have hj : Continuous fun ω : Rd d => ω j := (EuclideanSpace.proj j).continuous
  exact Complex.continuous_ofReal.continuousAt.comp
    (((hi.mul hj).neg.continuousAt).div (continuous_norm.pow 2).continuousAt hn)

theorem rieszSymbol_ebasis (i j k : Fin d) :
    rieszSymbol i j (ebasis k) = -((if i = k then 1 else 0) * (if j = k then 1 else 0) : ℝ) := by
  rw [rieszSymbol, norm_ebasis, one_pow, div_one, ebasis_apply, ebasis_apply]
  push_cast
  ring

/-- **`R_iR_j` is not constant off the origin**, for `d ≥ 2`. -/
theorem exists_rieszSymbol_ne (hd : 2 ≤ d) (i j : Fin d) :
    ∃ p q : Rd d, p ≠ 0 ∧ q ≠ 0 ∧ rieszSymbol i j p ≠ rieszSymbol i j q := by
  have he : ∀ k : Fin d, ebasis k ≠ 0 := fun k h => by
    have := norm_ebasis k
    rw [h, norm_zero] at this
    exact zero_ne_one this
  by_cases hij : i = j
  · subst hij
    obtain ⟨k, hk⟩ : ∃ k : Fin d, k ≠ i := by
      by_cases h0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [h0]; simp [Fin.ext_iff]⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm h0⟩
    refine ⟨ebasis i, ebasis k, he i, he k, ?_⟩
    rw [rieszSymbol_ebasis, rieszSymbol_ebasis, if_pos rfl, if_neg (Ne.symm hk)]
    norm_num
  · refine ⟨ebasis i, ebasis i + ebasis j, he i, fun h => ?_, ?_⟩
    · have := congrArg (fun v : Rd d => v i) h
      simp [ebasis_apply, hij] at this
    · rw [rieszSymbol_ebasis, if_pos rfl, if_neg (Ne.symm hij), rieszSymbol]
      have hi : (ebasis i + ebasis j) i = 1 := by simp [ebasis_apply, hij]
      have hj : (ebasis i + ebasis j) j = 1 := by simp [ebasis_apply, Ne.symm hij]
      have hn : ‖ebasis i + ebasis j‖ ^ 2 = 2 := by
        rw [@norm_add_sq_real, norm_ebasis, norm_ebasis, inner_ebasis_right, ebasis_apply,
          if_neg (Ne.symm hij)]
        norm_num
      rw [hi, hj, hn]
      norm_num

/-- **`prop:matern-hessian-riesz`** (`prop:matern-hessian`(4)), the traceless part is not
kernel-side: for `d ≥ 2` and no `i, j` is there a finite complex Borel measure `κ` with
`∂ᵢ∂ⱼu - (δᵢⱼ/d)Δu = κ * f` for every `f ∈ L²(ℝ^d)`; whereas the trace is `Δu = t⁻²(G_t - δ₀) * f`.
-/
theorem matern_hessian_not_kernel (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (G : Rd d → ℝ)
    (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ)) :
    (∀ i j : Fin d, ¬ ∃ κ : Fin 4 → Measure (Rd d), (∀ k, IsFiniteMeasure (κ k)) ∧
      ∀ (f : L2C d) (v : Fin d → Fin d → L2C d),
        (∀ a b, IsWeakPartial2 a b (gconvC G f) (v a b)) →
        ∀ᵐ x ∂volume, ((v i j : Rd d → ℂ) x -
            (if i = j then ((d : ℂ))⁻¹ else 0) * ∑ k, (v k k : Rd d → ℂ) x) =
          cmConv κ (f : Rd d → ℂ) x) ∧
      ∀ (f : L2C d) (v : Fin d → L2C d), (∀ k, IsWeakPartial2 k k (gconvC G f) (v k)) →
        ∀ᵐ x ∂volume, ∑ k, (v k : Rd d → ℂ) x =
          ((t ^ 2)⁻¹ : ℂ) * (gconvC G f x - f x) := by
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun i j ⟨κ, hκ, H⟩ => ?_, fun f v hv => ?_⟩
  · have hMK := tracelessSym_ae_eq_cmChar ht hGi hGhat i j κ hκ H
    have hF := traceless_limit_ae hd1 ht.ne' i j κ hκ hMK
    obtain ⟨p, q, hp, hq, hpq⟩ := exists_rieszSymbol_ne hd i j
    have h2π : -(2 * Real.pi) ≠ 0 := by have := Real.pi_pos; linarith
    have cont : ∀ x : Rd d, x ≠ 0 → ContinuousAt (fun ξ => ((t : ℂ) ^ 2)⁻¹ *
        (rieszSymbol i j ((-(2 * Real.pi)) • ξ) + (if i = j then ((d : ℂ))⁻¹ else 0)) -
          cmAtom κ) x := by
      intro x hx
      have h1 : ContinuousAt (fun ξ : Rd d => (-(2 * Real.pi)) • ξ) x :=
        (continuous_const_smul _).continuousAt
      have h2 := ContinuousAt.comp (g := rieszSymbol i j)
        (continuousAt_rieszSymbol i j (smul_ne_zero h2π hx)) h1
      exact (continuousAt_const.mul (h2.add continuousAt_const)).sub continuousAt_const
    have ep := eq_zero_of_ae_eq_zero_of_continuousAt hF (cont p hp)
    have eq := eq_zero_of_ae_eq_zero_of_continuousAt hF (cont q hq)
    simp only [rieszSymbol_smul_of_ne i j h2π] at ep eq
    apply hpq
    have ht2 : ((t : ℂ) ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 (by exact_mod_cast ht.ne'))
    have e := (sub_eq_zero.1 ep).trans (sub_eq_zero.1 eq).symm
    exact add_right_cancel (mul_left_cancel₀ ht2 e)
  · obtain ⟨-, -, -, htr⟩ := matern_hessian_riesz ht G hGi hGhat f
    exact htr v hv

end Pyramids
