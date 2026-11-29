/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.MaternHessian
import Pyramids.Matern.MaternChar
import AffineHemigroup.MaternNegativeMass

/-!
# `prop:matern-hessian-riesz`, clauses (2) and (3): the Hessian of the Matérn scale space

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:matern-hessian-riesz`. Wave 2, group K,
Q-0281.

Everything is read on Mathlib's `L²` transform through its embedding in the tempered distributions:
for `W ∈ L²` and a Schwartz `g`, `∫ (𝓕g) W = ∫ g (𝓕W)` (`integral_fourier_smul_L2`), and an `L²`
function is determined by these pairings (`fourier_eq_of_integral`). Three facts follow.

* **The transform of `u = G * f`.** For a Schwartz `g`, Fubini gives
  `∫ (𝓕g)(x) u(x) dx = ∫ f(y) ∫ G(z) (𝓕g)(z + y) dz dy`, and the inner integral is `𝓕(γ g)(y)` with
  `γ = 𝓕G` the symbol `γ_t(ξ) = (1 + (2πt)²|ξ|²)⁻¹`; so `∫ (𝓕g) u = ∫ g γ 𝓕f`, and `u` is the `L²`
  function `𝓕⁻¹(γ 𝓕f)` almost everywhere (`gconvC_ae_eq_fourierInv`), being locally integrable.
* **Weak derivatives from the transform.** If `𝓕W = A` and `2πiξₖA ∈ L²`, then `𝓕⁻¹(2πiξₖA)` is the
  weak derivative `∂ₖW`, tested against `φ` through the transform of `∂ₖφ`
  (`isWeakPartial_of_fourier`); two of them compose to `∂ᵢ∂ⱼ`.
* **Uniqueness.** Weak second derivatives in `L¹_loc` are unique almost everywhere
  (`ae_eq_of_isWeakPartial2`), so every `∂ᵢ∂ⱼu ∈ L²` has the transform `(2πiξᵢ)(2πiξⱼ)γ 𝓕f`.

The identities of multipliers are then pointwise algebra, with `γ_t(ξ)(1 + (2πt)²|ξ|²) = 1`, and the
sphere mean of `ωᵢωⱼ` is `integral_coord_mul_coord`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Complex
open scoped Topology RealInnerProductSpace ENNReal NNReal FourierTransform SchwartzMap LineDeriv

variable {d : ℕ}

/-- **Parseval against Schwartz functions**: `∫ (𝓕g) W = ∫ g (𝓕W)` for `W ∈ L²` and `g` Schwartz. -/
theorem integral_fourier_smul_L2 (W : L2C d) (g : 𝓢(Rd d, ℂ)) :
    ∫ x, 𝓕 g x • (W : Rd d → ℂ) x = ∫ x, g x • ((𝓕 W : L2C d) : Rd d → ℂ) x := by
  have h := congrArg (fun T : 𝓢'(Rd d, ℂ) => T g) (Lp.fourier_toTemperedDistribution_eq W)
  simpa [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] using h

/-- **The `L²` transform read against Schwartz functions**: `𝓕W = A` as soon as `∫ (𝓕g) W = ∫ g A`
for every Schwartz `g`. -/
theorem fourier_eq_of_integral {W A : L2C d}
    (h : ∀ g : 𝓢(Rd d, ℂ), ∫ x, 𝓕 g x • (W : Rd d → ℂ) x = ∫ x, g x • (A : Rd d → ℂ) x) :
    (𝓕 W : L2C d) = A := by
  have hinj : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure (Rd d)) 2) :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot
  apply hinj
  ext g
  simp only [Lp.toTemperedDistributionCLM_apply]
  rw [← Lp.fourier_toTemperedDistribution_eq]
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
  exact h g


/-- **The weak derivative read on the transform**: if `u = W` a.e., `𝓕W = A` and
`B(ξ) = 2πiξₖ A(ξ)` with `B ∈ L²`, then the weak derivative `∂ₖu` is `𝓕⁻¹B`. -/
theorem isWeakPartial_of_fourier {u : Rd d → ℂ} {W A B : L2C d} (huW : u =ᵐ[volume] W)
    (hA : (𝓕 W : L2C d) = A) (k : Fin d)
    (hB : (B : Rd d → ℂ) =ᵐ[volume]
      fun ξ => (2 * Real.pi * I * (ξ k : ℂ)) * (A : Rd d → ℂ) ξ) :
    IsWeakPartial k u ((𝓕⁻ B : L2C d) : Rd d → ℂ) := by
  intro φ hφ
  set φS := hφ.toSchwartz with hφS
  have hD : ∀ x, fderiv ℝ φ x (ebasis k) = (∂_{ebasis k} φS) x := by
    intro x
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rfl
  have h1 : ∫ x, u x * fderiv ℝ φ x (ebasis k) =
      ∫ x, 𝓕 (𝓕⁻ (∂_{ebasis k} φS)) x • (W : Rd d → ℂ) x := by
    rw [FourierTransform.fourier_fourierInv_eq]
    refine integral_congr_ae ?_
    filter_upwards [huW] with x hx
    rw [hx, hD, smul_eq_mul, mul_comm]
  have h2 : ∫ x, ((𝓕⁻ B : L2C d) : Rd d → ℂ) x * φ x =
      ∫ x, 𝓕 (𝓕⁻ φS) x • ((𝓕⁻ B : L2C d) : Rd d → ℂ) x := by
    rw [FourierTransform.fourier_fourierInv_eq]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [hφS, IsTestFn.toSchwartz_apply, smul_eq_mul]
    ring
  rw [h1, h2, integral_fourier_smul_L2, integral_fourier_smul_L2, hA,
    FourierTransform.fourier_fourierInv_eq, SchwartzMap.fourierInv_lineDerivOp_eq, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [hB] with ξ hξ
  have ht : (inner ℝ · (ebasis k : Rd d)).HasTemperateGrowth := by fun_prop
  rw [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht, hξ, inner_ebasis_right]
  simp only [smul_eq_mul, Complex.real_smul]
  ring

/-- **Weak second derivatives are unique** among locally integrable functions. -/
theorem ae_eq_of_isWeakPartial2 {u v w : Rd d → ℂ} {i j : Fin d} (hv : LocallyIntegrable v)
    (hw : LocallyIntegrable w) (h1 : IsWeakPartial2 i j u v) (h2 : IsWeakPartial2 i j u w) :
    v =ᵐ[volume] w := by
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.sub hw) fun g hg hgs => by
    have hT : IsTestFn fun x => (g x : ℂ) :=
      ⟨Complex.ofRealCLM.contDiff.comp hg, hgs.comp_left Complex.ofReal_zero⟩
    have hc : Continuous fun x => (g x : ℂ) := hT.differentiable.continuous
    have i1 := hv.integrable_smul_left_of_hasCompactSupport hc hT.2
    have i2 := hw.integrable_smul_left_of_hasCompactSupport hc hT.2
    have e := (h1 _ hT).symm.trans (h2 _ hT)
    have e' : ∫ x, (g x : ℂ) • v x = ∫ x, (g x : ℂ) • w x := by
      simp only [smul_eq_mul]
      simpa only [mul_comm] using e
    have hfun : (fun x => g x • (v - w) x) = fun x => (g x : ℂ) • v x - (g x : ℂ) • w x := by
      funext x
      simp only [Pi.sub_apply, smul_sub, Complex.real_smul, smul_eq_mul]
    rw [hfun, integral_sub i1 i2, e', sub_self]
  filter_upwards [h] with x hx
  exact sub_eq_zero.1 hx

/-! ## The symbol of `G_t` in Mathlib's normalisation -/

/-- **`γ_t(ξ) := (1 + t²|2πξ|²)⁻¹`**, the transform `𝓕G_t(ξ) = Ĝ_t(-2πξ)`. -/
noncomputable def maternSym (t : ℝ) (ξ : Rd d) : ℂ :=
  (((1 + t ^ 2 * ‖(-(2 * Real.pi)) • ξ‖ ^ 2)⁻¹ : ℝ) : ℂ)

theorem maternSym_eq (t : ℝ) (ξ : Rd d) :
    maternSym t ξ = (((1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [maternSym, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
  congr 3
  ring

theorem hasTemperateGrowth_maternSym (t : ℝ) : (maternSym (d := d) t).HasTemperateGrowth := by
  have h : maternSym (d := d) t =
      fun ξ => (((1 + ‖(t * (-(2 * Real.pi))) • ξ‖ ^ 2) ^ (-1 : ℝ) : ℝ) : ℂ) := by
    funext ξ
    rw [maternSym, Real.rpow_neg_one, mul_smul, norm_smul (t : ℝ), Real.norm_eq_abs, mul_pow,
      sq_abs]
  rw [h]
  have h1 := Function.hasTemperateGrowth_one_add_norm_sq_rpow (Rd d) (-1)
  have h2 : (fun ξ : Rd d => (t * (-(2 * Real.pi))) • ξ).HasTemperateGrowth :=
    ((t * (-(2 * Real.pi))) • ContinuousLinearMap.id ℝ (Rd d)).hasTemperateGrowth
  exact (show Function.HasTemperateGrowth (fun x : ℝ => (x : ℂ)) by fun_prop).comp (h1.comp h2)

theorem norm_maternSym_le (t : ℝ) (ξ : Rd d) : ‖maternSym t ξ‖ ≤ 1 := by
  rw [maternSym, Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < 1 + t ^ 2 * ‖(-(2 * Real.pi)) • ξ‖ ^ 2)]
  have h0 : 0 ≤ t ^ 2 * ‖(-(2 * Real.pi)) • ξ‖ ^ 2 := by positivity
  exact inv_le_one_of_one_le₀ (by linarith)

theorem continuous_maternSym (t : ℝ) : Continuous (maternSym (d := d) t) := by
  unfold maternSym
  refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun ξ => ?_)
  positivity

/-- `𝓕G = γ_t` for the kernel of the statement. -/
theorem fourier_eq_maternSym {t : ℝ} {G : Rd d → ℝ}
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (ξ : Rd d) : 𝓕 (fun x => (G x : ℂ)) ξ = maternSym t ξ := by
  have h := fourierPlus_eq_fourier (fun x => (G x : ℂ)) ((-(2 * Real.pi)) • ξ)
  rw [smul_smul, show -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 by field_simp, one_smul, hGhat] at h
  rw [← h, maternSym]

/-! ## The transform of `G * f` on `L²` -/

/-- **`∫ K(z) (𝓕g)(z + y) dz = 𝓕(γ g)(y)`** when `𝓕K = γ`: Fubini in `(z, ξ)`. -/
theorem integral_mul_fourier_add {K : Rd d → ℝ} (hK : Integrable K) {γ : Rd d → ℂ}
    (hγ : γ.HasTemperateGrowth) (hKγ : ∀ ξ, 𝓕 (fun z => (K z : ℂ)) ξ = γ ξ)
    (g : 𝓢(Rd d, ℂ)) (y : Rd d) :
    ∫ z, (K z : ℂ) * 𝓕 g (z + y) = 𝓕 (SchwartzMap.smulLeftCLM ℂ γ g) y := by
  have hF : Integrable (fun p : Rd d × Rd d => (K p.1 : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1 + y⟫) * I) • g p.2))
      ((volume : Measure (Rd d)).prod volume) := by
    have hm : Integrable (fun p : Rd d × Rd d => (K p.1 : ℂ) * g p.2)
        ((volume : Measure (Rd d)).prod volume) :=
      hK.ofReal.mul_prod g.integrable
    refine hm.norm.mono' ?_ (Eventually.of_forall fun p => ?_)
    · exact (hK.ofReal.1.comp_fst).mul
        ((by fun_prop : Continuous fun p : Rd d × Rd d =>
          Complex.exp (↑(-2 * Real.pi * ⟪p.2, p.1 + y⟫) * I) • g p.2).aestronglyMeasurable)
    · simp only [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact le_rfl
  have hL : ∀ z, (K z : ℂ) * 𝓕 g (z + y) =
      ∫ ξ, (K z : ℂ) * (Complex.exp (↑(-2 * Real.pi * ⟪ξ, z + y⟫) * I) • g ξ) := by
    intro z
    rw [SchwartzMap.fourier_coe, Real.fourier_eq', integral_const_mul]
  simp_rw [hL]
  rw [integral_integral_swap (f := fun (z ξ : Rd d) => (K z : ℂ) *
      (Complex.exp (↑(-2 * Real.pi * ⟪ξ, z + y⟫) * I) • g ξ)) hF, SchwartzMap.fourier_coe,
    Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [SchwartzMap.smulLeftCLM_apply_apply hγ, ← hKγ ξ, Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [inner_add_right, real_inner_comm ξ z]
  push_cast
  rw [show (-2 * (Real.pi : ℂ) * ((⟪ξ, z⟫ : ℝ) + (⟪ξ, y⟫ : ℝ))) * I =
      (-2 * Real.pi * (⟪ξ, y⟫ : ℝ)) * I + (-2 * Real.pi * (⟪ξ, z⟫ : ℝ)) * I by ring,
    Complex.exp_add]
  ring

/-- **Locally integrable functions are determined by their pairings with Schwartz functions.** -/
theorem ae_eq_of_integral_schwartz_mul {a b : Rd d → ℂ} (ha : LocallyIntegrable a volume)
    (hb : LocallyIntegrable b volume)
    (h : ∀ g : 𝓢(Rd d, ℂ), ∫ x, g x * a x = ∫ x, g x * b x) : a =ᵐ[volume] b := by
  have h0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero (ha.sub hb) fun g hg hgs => by
    have hT : IsTestFn fun x => (g x : ℂ) :=
      ⟨Complex.ofRealCLM.contDiff.comp hg, hgs.comp_left Complex.ofReal_zero⟩
    have hc : Continuous fun x => (g x : ℂ) := hT.differentiable.continuous
    have i1 := ha.integrable_smul_left_of_hasCompactSupport hc hT.2
    have i2 := hb.integrable_smul_left_of_hasCompactSupport hc hT.2
    have e := h hT.toSchwartz
    simp only [IsTestFn.toSchwartz_apply] at e
    have hfun : (fun x => g x • (a - b) x) = fun x => (g x : ℂ) • a x - (g x : ℂ) • b x := by
      funext x
      simp only [Pi.sub_apply, smul_sub, Complex.real_smul, smul_eq_mul]
    rw [hfun, integral_sub i1 i2]
    simp only [smul_eq_mul]
    rw [e, sub_self]
  filter_upwards [h0] with x hx
  exact sub_eq_zero.1 hx

/-- **The transform of `K * f` for `f ∈ L²`**: if `K ∈ L¹` has `𝓕K = γ` with `γ` of temperate
growth, then `K * f = 𝓕⁻¹(γ 𝓕f)` almost everywhere. -/
theorem gconvC_ae_eq_fourierInv {K : Rd d → ℝ} (hK : Integrable K) {γ : Rd d → ℂ}
    (hγ : γ.HasTemperateGrowth) (hKγ : ∀ ξ, 𝓕 (fun z => (K z : ℂ)) ξ = γ ξ) (f A : L2C d)
    (hA : (A : Rd d → ℂ) =ᵐ[volume] fun ξ => γ ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ) :
    gconvC K f =ᵐ[volume] ((𝓕⁻ A : L2C d) : Rd d → ℂ) := by
  have key : ∀ g : 𝓢(Rd d, ℂ), ∫ x, g x * gconvC K f x =
      ∫ x, g x * ((𝓕⁻ A : L2C d) : Rd d → ℂ) x := by
    intro g
    set h := 𝓕⁻ g with hh
    have hg : g = 𝓕 h := (FourierTransform.fourier_fourierInv_eq g).symm
    have hC : ∀ x, ‖𝓕 h x‖ ≤ SchwartzMap.seminorm ℂ 0 0 (𝓕 h) := fun x =>
      SchwartzMap.norm_le_seminorm ℂ _ x
    have e1 : ∫ x, g x * gconvC K f x =
        ∫ y, (f : Rd d → ℂ) y * ∫ z, (K z : ℂ) * 𝓕 h (z + y) := by
      rw [← integral_gconvC_mul hK f (𝓕 h).integrable hC, hg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      ring
    have e2 : ∫ y, (f : Rd d → ℂ) y * ∫ z, (K z : ℂ) * 𝓕 h (z + y) =
        ∫ y, 𝓕 (SchwartzMap.smulLeftCLM ℂ γ h) y • (f : Rd d → ℂ) y := by
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      simp only
      rw [integral_mul_fourier_add hK hγ hKγ h y, smul_eq_mul, mul_comm]
    have e4 : ∫ ξ, SchwartzMap.smulLeftCLM ℂ γ h ξ • ((𝓕 f : L2C d) : Rd d → ℂ) ξ =
        ∫ ξ, h ξ • (A : Rd d → ℂ) ξ := by
      refine integral_congr_ae ?_
      filter_upwards [hA] with ξ hξ
      rw [SchwartzMap.smulLeftCLM_apply_apply hγ, hξ, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    have e5 : ∫ ξ, h ξ • (A : Rd d → ℂ) ξ = ∫ x, 𝓕 h x • ((𝓕⁻ A : L2C d) : Rd d → ℂ) x := by
      rw [integral_fourier_smul_L2, FourierTransform.fourier_fourierInv_eq]
    rw [e1, e2, integral_fourier_smul_L2, e4, e5, ← hg]
    simp only [smul_eq_mul]
  exact ae_eq_of_integral_schwartz_mul (locallyIntegrable_gconvC hK f)
    ((Lp.memLp (𝓕⁻ A : L2C d)).locallyIntegrable (by norm_num)) key

/-! ## The weak derivatives of `u = G_t * f` -/

theorem abs_coord_le_norm (ξ : Rd d) (k : Fin d) : |ξ k| ≤ ‖ξ‖ := by
  have := PiLp.norm_apply_le ξ k
  simpa [Real.norm_eq_abs] using this

/-- An `L²` function times a bounded measurable multiplier is in `L²`. -/
theorem exists_L2_mul {m : Rd d → ℂ} (hm : AEStronglyMeasurable m volume) {C : ℝ}
    (hC : ∀ ξ, ‖m ξ‖ ≤ C) (F : L2C d) :
    ∃ B : L2C d, (B : Rd d → ℂ) =ᵐ[volume] fun ξ => m ξ * (F : Rd d → ℂ) ξ := by
  have h : MemLp (fun ξ => m ξ * (F : Rd d → ℂ) ξ) 2 volume :=
    (Lp.memLp F).of_le_mul (c := C) (hm.mul (Lp.memLp F).1) (Eventually.of_forall fun ξ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC ξ) (norm_nonneg _))
  exact ⟨h.toLp _, h.coeFn_toLp⟩

/-- **`2πiξₖ`**, the symbol of `∂ₖ` in Mathlib's normalisation. -/
noncomputable def dSym (k : Fin d) (ξ : Rd d) : ℂ := 2 * Real.pi * I * (ξ k : ℂ)

theorem continuous_dSym (k : Fin d) : Continuous (dSym (d := d) k) := by
  unfold dSym
  have : Continuous fun ξ : Rd d => ξ k := (EuclideanSpace.proj k).continuous
  fun_prop

theorem norm_dSym (k : Fin d) (ξ : Rd d) : ‖dSym k ξ‖ = 2 * Real.pi * |ξ k| := by
  rw [dSym, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos, RCLike.norm_ofNat]
  ring

theorem maternSym_re_eq (t : ℝ) (ξ : Rd d) :
    ‖maternSym t ξ‖ = (1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2)⁻¹ := by
  rw [maternSym_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]

theorem norm_dSym_mul_maternSym_le {t : ℝ} (ht : 0 < t) (k : Fin d) (ξ : Rd d) :
    ‖dSym k ξ * maternSym t ξ‖ ≤ 1 / t := by
  rw [norm_mul, norm_dSym, maternSym_re_eq, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) ht]
  have h1 := abs_coord_le_norm ξ k
  have hπ := Real.pi_pos
  have h2 : 2 * Real.pi * |ξ k| * t ≤ 2 * Real.pi * t * ‖ξ‖ := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi * t)
    linarith
  nlinarith [sq_nonneg (2 * Real.pi * t * ‖ξ‖ - 1)]

theorem norm_dSym_mul_dSym_mul_maternSym_le {t : ℝ} (ht : 0 < t) (i j : Fin d) (ξ : Rd d) :
    ‖dSym i ξ * dSym j ξ * maternSym t ξ‖ ≤ 1 / t ^ 2 := by
  rw [norm_mul, norm_mul, norm_dSym, norm_dSym, maternSym_re_eq, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hi := abs_coord_le_norm ξ i
  have hj := abs_coord_le_norm ξ j
  have hπ := Real.pi_pos
  have h2 : |ξ i| * |ξ j| ≤ ‖ξ‖ ^ 2 := by
    rw [sq]
    exact mul_le_mul hi hj (abs_nonneg _) (norm_nonneg _)
  have h3 : 2 * Real.pi * |ξ i| * (2 * Real.pi * |ξ j|) * t ^ 2 ≤
      (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 * Real.pi * t) ^ 2)
    nlinarith
  nlinarith

/-- **The core of `prop:matern-hessian`(2)–(4)**: `u := G_t * f` is `𝓕⁻¹(γ_t 𝓕f)` almost
everywhere, its weak derivatives of order `1` and `2` exist in `L²`, and every weak second
derivative `∂ᵢ∂ⱼu ∈ L²` has the transform `(2πiξᵢ)(2πiξⱼ)γ_t 𝓕f`. -/
theorem matern_riesz_core {t : ℝ} (ht : 0 < t) {G : Rd d → ℝ} (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (f : L2C d) :
    ∃ W : L2C d, gconvC G f =ᵐ[volume] (W : Rd d → ℂ) ∧
      ((𝓕 W : L2C d) : Rd d → ℂ) =ᵐ[volume]
        (fun ξ => maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ) ∧
      (∀ k, ∃ v : L2C d, IsWeakPartial k (gconvC G f) v) ∧
      (∀ i j, ∃ v : L2C d, IsWeakPartial2 i j (gconvC G f) v) ∧
      ∀ i j (v : L2C d), IsWeakPartial2 i j (gconvC G f) v →
        ((𝓕 v : L2C d) : Rd d → ℂ) =ᵐ[volume]
          fun ξ => dSym i ξ * dSym j ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ := by
  obtain ⟨A, hA⟩ := exists_L2_mul (continuous_maternSym (d := d) t).aestronglyMeasurable
    (norm_maternSym_le t) (𝓕 f)
  have hUW := gconvC_ae_eq_fourierInv hGi (hasTemperateGrowth_maternSym t)
    (fourier_eq_maternSym hGhat) f A hA
  have hFW : (𝓕 (𝓕⁻ A : L2C d) : L2C d) = A := FourierTransform.fourier_fourierInv_eq A
  -- first derivatives
  have hD1 : ∀ k, ∃ B : L2C d, (B : Rd d → ℂ) =ᵐ[volume]
      fun ξ => dSym k ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ := fun k =>
    exists_L2_mul ((continuous_dSym k).mul (continuous_maternSym t)).aestronglyMeasurable
      (norm_dSym_mul_maternSym_le ht k) (𝓕 f)
  have hW1 : ∀ k (B : L2C d), (B : Rd d → ℂ) =ᵐ[volume]
      (fun ξ => dSym k ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ) →
      IsWeakPartial k (gconvC G f) ((𝓕⁻ B : L2C d) : Rd d → ℂ) := by
    intro k B hB
    refine isWeakPartial_of_fourier hUW hFW k ?_
    filter_upwards [hB, hA] with ξ h1 h2
    rw [h1, h2, dSym]
    ring
  -- second derivatives
  have hD2 : ∀ i j, ∃ B : L2C d, (B : Rd d → ℂ) =ᵐ[volume]
      fun ξ => dSym i ξ * dSym j ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ := fun i j =>
    exists_L2_mul (((continuous_dSym i).mul (continuous_dSym j)).mul
      (continuous_maternSym t)).aestronglyMeasurable
      (norm_dSym_mul_dSym_mul_maternSym_le ht i j) (𝓕 f)
  have hW2 : ∀ i j (B : L2C d), (B : Rd d → ℂ) =ᵐ[volume]
      (fun ξ => dSym i ξ * dSym j ξ * maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ) →
      IsWeakPartial2 i j (gconvC G f) ((𝓕⁻ B : L2C d) : Rd d → ℂ) := by
    intro i j B hB
    obtain ⟨B1, hB1⟩ := hD1 i
    refine (hW1 i B1 hB1).isWeakPartial2 ?_
    refine isWeakPartial_of_fourier (Eventually.of_forall fun _ => rfl)
      (FourierTransform.fourier_fourierInv_eq B1) j ?_
    filter_upwards [hB, hB1] with ξ h1 h2
    rw [h1, h2, dSym, dSym]
    ring
  refine ⟨𝓕⁻ A, hUW, ?_, fun k => ?_, fun i j => ?_, fun i j v hv => ?_⟩
  · rw [hFW]
    exact hA
  · obtain ⟨B, hB⟩ := hD1 k
    exact ⟨𝓕⁻ B, hW1 k B hB⟩
  · obtain ⟨B, hB⟩ := hD2 i j
    exact ⟨𝓕⁻ B, hW2 i j B hB⟩
  · obtain ⟨B, hB⟩ := hD2 i j
    have hloc : ∀ w : L2C d, LocallyIntegrable (w : Rd d → ℂ) volume := fun w =>
      (Lp.memLp w).locallyIntegrable (by norm_num)
    have hv' : v = 𝓕⁻ B :=
      Lp.ext (ae_eq_of_isWeakPartial2 (hloc v) (hloc _) hv (hW2 i j B hB))
    rw [hv', FourierTransform.fourier_fourierInv_eq]
    exact hB

/-! ## `prop:matern-hessian-riesz`, clause (2) -/

/-- `γ_t(ξ)(1 + (2πt)²|ξ|²) = 1`. -/
theorem maternSym_mul_eq_one (t : ℝ) (ξ : Rd d) :
    maternSym t ξ * (((1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2 : ℝ)) : ℂ) = 1 := by
  have h : (1 + (2 * Real.pi * t) ^ 2 * ‖ξ‖ ^ 2 : ℝ) ≠ 0 := by positivity
  rw [maternSym_eq, ← Complex.ofReal_mul, inv_mul_cancel₀ h, Complex.ofReal_one]

/-- `R_iR_j` has an even symbol, homogeneous of degree `0`. -/
theorem rieszSymbol_smul_of_ne (i j : Fin d) {c : ℝ} (hc : c ≠ 0) (ω : Rd d) :
    rieszSymbol i j (c • ω) = rieszSymbol i j ω := by
  rw [rieszSymbol, rieszSymbol, norm_smul, Real.norm_eq_abs]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  rcases eq_or_ne ‖ω‖ 0 with h | h
  · simp [h]
  · rw [mul_pow, sq_abs]
    field_simp

theorem rieszSymbol_mul_norm_sq (i j : Fin d) {ξ : Rd d} (hξ : ξ ≠ 0) :
    rieszSymbol i j ξ * (‖ξ‖ : ℂ) ^ 2 = -((ξ i : ℂ) * (ξ j : ℂ)) := by
  have hn : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hξ)
  rw [rieszSymbol, ← Complex.ofReal_pow, ← Complex.ofReal_mul, div_mul_cancel₀ _ hn]
  push_cast
  ring

/-- The identity of multipliers: `t²(2πiξᵢ)(2πiξⱼ)γ_t = R_iR_j(-2πξ)(1 - γ_t)`, at every `ξ`. -/
theorem riesz_mul_eq (t : ℝ) (i j : Fin d) (ξ : Rd d) (F : ℂ) :
    ((t ^ 2 : ℝ) : ℂ) * (dSym i ξ * dSym j ξ * maternSym t ξ * F) =
      rieszSymbol i j ((-(2 * Real.pi)) • ξ) * (F - maternSym t ξ * F) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · simp [dSym, rieszSymbol]
  rw [rieszSymbol_smul_of_ne i j (by have := Real.pi_pos; linarith : -(2 * Real.pi) ≠ 0)]
  have hγ := maternSym_mul_eq_one t ξ
  have key := rieszSymbol_mul_norm_sq i j hξ
  push_cast at hγ ⊢
  rw [dSym, dSym]
  linear_combination ((t : ℂ) ^ 2 * (2 * (Real.pi : ℂ)) ^ 2 * ((ξ i : ℂ) * (ξ j : ℂ)) *
      maternSym t ξ * F) * Complex.I_sq + (rieszSymbol i j ξ * F) * hγ -
    (maternSym t ξ * (2 * (Real.pi : ℂ)) ^ 2 * (t : ℂ) ^ 2 * F) * key

/-- The trace of the multipliers: `∑ᵢ (2πiξᵢ)²γ_t = t⁻²(γ_t - 1)`. -/
theorem sum_dSym_sq_mul (t : ℝ) (ht : t ≠ 0) (ξ : Rd d) (F : ℂ) :
    ∑ i, dSym i ξ * dSym i ξ * maternSym t ξ * F =
      ((t ^ 2 : ℂ))⁻¹ * (maternSym t ξ * F - F) := by
  have hsum : ∑ i, dSym i ξ * dSym i ξ = -(2 * Real.pi) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dSym]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
  have hγ := maternSym_mul_eq_one t ξ
  push_cast at hγ ⊢
  have hT : ((t : ℂ) ^ 2) * ((t : ℂ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast ht))
  linear_combination (maternSym t ξ * F * (2 * (Real.pi : ℂ)) ^ 2 * (‖ξ‖ : ℂ) ^ 2) * hT -
    (((t : ℂ) ^ 2)⁻¹ * F) * hγ

/-- **`prop:matern-hessian-riesz`** (`prop:matern-hessian`(2)): `u := G_t * f ∈ H²(ℝ^d)`, and every
family of weak derivatives `∂ᵢ∂ⱼu` satisfies `∂ᵢ∂ⱼu = t⁻²R_iR_j(f - u)`, with trace
`Δu = t⁻²(u - f)`. -/
theorem matern_hessian_riesz {t : ℝ} (ht : 0 < t) (G : Rd d → ℝ)
    (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (f : L2C d) :
    ∃ hu : MemLp (gconvC G f) 2 volume, IsH2 (gconvC G f) ∧
      (∀ (i j : Fin d) (v : L2C d), IsWeakPartial2 i j (gconvC G f) v →
        IsL2Multiplier (rieszSymbol i j) (f - hu.toLp (gconvC G f)) (((t ^ 2 : ℝ) : ℂ) • v)) ∧
      ∀ v : Fin d → L2C d, (∀ i, IsWeakPartial2 i i (gconvC G f) (v i)) →
        ∀ᵐ x ∂volume, ∑ i, (v i : Rd d → ℂ) x = ((t ^ 2)⁻¹ : ℂ) * (gconvC G f x - f x) := by
  obtain ⟨W, hUW, hFW, h1, h2, h2u⟩ := matern_riesz_core ht hGi hGhat f
  have hu : MemLp (gconvC G f) 2 volume := (Lp.memLp W).ae_eq hUW.symm
  have huW : hu.toLp (gconvC G f) = W := Lp.ext (hu.coeFn_toLp.trans hUW)
  refine ⟨hu, ⟨hu, fun k => ?_, fun i j => ?_⟩, fun i j v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨v, hv⟩ := h1 k
    exact ⟨v, Lp.memLp v, hv⟩
  · obtain ⟨v, hv⟩ := h2 i j
    exact ⟨v, Lp.memLp v, hv⟩
  · rw [huW, IsL2Multiplier, FourierTransform.fourier_smul, sub_eq_add_neg,
      FourierTransform.fourier_add, FourierTransform.fourier_neg]
    filter_upwards [Lp.coeFn_smul (((t ^ 2 : ℝ) : ℂ)) (𝓕 v : L2C d),
      Lp.coeFn_add (𝓕 f : L2C d) (-(𝓕 W : L2C d)), Lp.coeFn_neg (𝓕 W : L2C d), h2u i j v hv,
      hFW] with ξ e1 e2 e3 e4 e5
    rw [e1, e2, Pi.smul_apply, Pi.add_apply, e3, Pi.neg_apply, e4, e5, smul_eq_mul,
      riesz_mul_eq t i j ξ, ← sub_eq_add_neg]
  · -- the trace, read on the transform
    have hFS : (𝓕 (∑ i, v i) : L2C d) = 𝓕 (((t ^ 2 : ℂ))⁻¹ • (W - f)) := by
      rw [FourierTransform.fourier_sum, FourierTransform.fourier_smul, sub_eq_add_neg,
        FourierTransform.fourier_add, FourierTransform.fourier_neg]
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ fun i => (𝓕 (v i) : L2C d),
        ae_all_iff.2 fun i => h2u i i (v i) (hv i),
        Lp.coeFn_smul (((t ^ 2 : ℂ))⁻¹) ((𝓕 W : L2C d) + -(𝓕 f : L2C d)),
        Lp.coeFn_add (𝓕 W : L2C d) (-(𝓕 f : L2C d)), Lp.coeFn_neg (𝓕 f : L2C d), hFW]
        with ξ e1 e2 e3 e4 e5 e6
      rw [e1, e3, Pi.smul_apply, e4, Pi.add_apply, e5, Pi.neg_apply, e6, smul_eq_mul]
      simp_rw [e2]
      rw [sum_dSym_sq_mul t ht.ne']
      ring
    have hS : ∑ i, v i = ((t ^ 2 : ℂ))⁻¹ • (W - f) := by
      have h := congrArg (fun F : L2C d => (𝓕⁻ F : L2C d)) hFS
      simpa only [FourierTransform.fourierInv_fourier_eq] using h
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v, hUW,
      Lp.coeFn_smul (((t ^ 2 : ℂ))⁻¹) (W - f), Lp.coeFn_sub W f] with x e1 e2 e3 e4
    rw [← e1, hS, e3, Pi.smul_apply, e4, Pi.sub_apply, e2, smul_eq_mul]

/-! ## `prop:matern-hessian-riesz`, clause (3) -/

/-- `R_iR_j` has a symbol homogeneous of degree `0`. -/
theorem rieszSymbol_smul (i j : Fin d) {c : ℝ} (hc : 0 < c) (ω : Rd d) :
    rieszSymbol i j (c • ω) = rieszSymbol i j ω :=
  rieszSymbol_smul_of_ne i j hc.ne' ω

/-- **`h_ij` has mean `0` over the unit sphere**: `∫ ωᵢωⱼ σ̄(dω) = δᵢⱼ/d`. -/
theorem integral_rieszSymbol_normSphere (hd : 1 ≤ d) (i j : Fin d) :
    ∫ ω, (rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0) ∂(normSphere d) = 0 := by
  haveI := isProbabilityMeasure_normSphere (d := d) hd
  have hc : ∀ᵐ ω ∂(normSphere d), (rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0) =
      (((-(ω i * ω j)) + (if i = j then ((d : ℝ))⁻¹ else 0) : ℝ) : ℂ) := by
    filter_upwards [ae_normSphere_norm] with ω hω
    rw [rieszSymbol, hω]
    split_ifs <;> push_cast <;> ring
  have h1 : Integrable (fun ω : Rd d => -(ω i * ω j)) (normSphere d) :=
    integrable_normSphere hd (f := fun ω : Rd d => -(ω i * ω j)) (by fun_prop)
  rw [integral_congr_ae hc, integral_complex_ofReal,
    integral_add h1 (integrable_const _), integral_neg,
    integral_const, integral_coord_mul_coord hd]
  simp only [probReal_univ, one_smul]
  split_ifs <;> simp

/-- **`prop:matern-hessian-riesz`** (`prop:matern-hessian`(3)), the traceless part:
`∂ᵢ∂ⱼu - (δᵢⱼ/d)Δu = t⁻²(R_iR_j + δᵢⱼ/d)(f - u)`, and the multiplier
`hᵢⱼ(ω) := -ωᵢωⱼ/|ω|² + δᵢⱼ/d` is homogeneous of degree `0` with mean `0` over the unit sphere. -/
theorem matern_hessian_traceless (hd : 1 ≤ d) {t : ℝ} (ht : 0 < t) (G : Rd d → ℝ)
    (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d, fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ)) :
    (∀ (f : L2C d) (hu : MemLp (gconvC G f) 2 volume) (v : Fin d → Fin d → L2C d),
      (∀ i j, IsWeakPartial2 i j (gconvC G f) (v i j)) → ∀ i j,
        IsL2Multiplier (fun ω => rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0)
          (f - hu.toLp (gconvC G f))
          (((t ^ 2 : ℝ) : ℂ) • (v i j - (if i = j then ((d : ℂ))⁻¹ else 0) • ∑ k, v k k))) ∧
      ∀ i j : Fin d,
        (∀ c : ℝ, 0 < c → ∀ ω : Rd d,
          rieszSymbol i j (c • ω) + (if i = j then ((d : ℂ))⁻¹ else 0) =
            rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0) ∧
        ∫ ω, (rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0) ∂(normSphere d) = 0 := by
  refine ⟨fun f hu v hv i j => ?_, fun i j =>
    ⟨fun c hc ω => by rw [rieszSymbol_smul i j hc], integral_rieszSymbol_normSphere hd i j⟩⟩
  obtain ⟨W, hUW, hFW, -, -, h2u⟩ := matern_riesz_core ht hGi hGhat f
  have huW : hu.toLp (gconvC G f) = W := Lp.ext (hu.coeFn_toLp.trans hUW)
  set c : ℂ := if i = j then ((d : ℂ))⁻¹ else 0 with hc
  rw [huW, IsL2Multiplier, FourierTransform.fourier_smul, sub_eq_add_neg (v i j),
    FourierTransform.fourier_add, FourierTransform.fourier_neg, FourierTransform.fourier_smul,
    FourierTransform.fourier_sum, sub_eq_add_neg f, FourierTransform.fourier_add,
    FourierTransform.fourier_neg]
  filter_upwards [Lp.coeFn_smul (((t ^ 2 : ℝ) : ℂ))
      ((𝓕 (v i j) : L2C d) + -(c • ∑ k, (𝓕 (v k k) : L2C d))),
    Lp.coeFn_add (𝓕 (v i j) : L2C d) (-(c • ∑ k, (𝓕 (v k k) : L2C d))),
    Lp.coeFn_neg (c • ∑ k, (𝓕 (v k k) : L2C d)),
    Lp.coeFn_smul c (∑ k, (𝓕 (v k k) : L2C d)),
    Lp.coeFn_fun_finsetSum Finset.univ fun k => (𝓕 (v k k) : L2C d),
    ae_all_iff.2 fun k => h2u k k (v k k) (hv k k), h2u i j (v i j) (hv i j),
    Lp.coeFn_add (𝓕 f : L2C d) (-(𝓕 W : L2C d)), Lp.coeFn_neg (𝓕 W : L2C d), hFW]
    with ξ e1 e2 e3 e4 e5 e6 e7 e8 e9 e10
  rw [e1, Pi.smul_apply, e2, Pi.add_apply, e3, Pi.neg_apply, e4, Pi.smul_apply, e5, e7, e8,
    Pi.add_apply, e9, Pi.neg_apply, e10, smul_eq_mul, smul_eq_mul]
  simp_rw [e6]
  rw [sum_dSym_sq_mul t ht.ne']
  have hR := riesz_mul_eq t i j ξ (((𝓕 f : L2C d) : Rd d → ℂ) ξ)
  have hT : ((t : ℂ) ^ 2) * ((t : ℂ) ^ 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (pow_ne_zero 2 (by exact_mod_cast ht.ne'))
  push_cast at hR ⊢
  linear_combination hR + (-(c * (maternSym t ξ * ((𝓕 f : L2C d) : Rd d → ℂ) ξ -
    ((𝓕 f : L2C d) : Rd d → ℂ) ξ))) * hT

end Pyramids

