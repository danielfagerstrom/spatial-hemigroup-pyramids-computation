/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Jet.GridJet
import Pyramids.Fourier.Torus

/-!
# `prop:grid-jet`: the clauses that read Fourier series on the phase cube

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:grid-jet`. Phase 5, wave 3b. Four of the
node's six remaining declarations, on the bridge `Pyramids.Fourier.Torus`; clause (5)'s two others
are `Jet/GridJetDecay.lean`'s. The statements are the skeleton's, unchanged.

* **The symbol of `δᵢ²` on coefficients** (`gridCoeff_neg_axisSymbol_mul`): `-D_{h,i}` is
  `h⁻²(e^{iϑᵢ} - 2 + e^{-iϑᵢ})`, and a character shifts the coefficients.
* **Clause (2)** (`grid_jet_2`). Riesz–Fischer gives `F_f` with coefficients `f`; the series of
  `κ_t` is `(1 + t²D_h)⁻¹`, so the coefficients of `κ̂F_f` are `κ_t * f = u`
  (`gridCoeff_gridFourier_mul`). The witness of the multiplier relation is
  `F := (κ̂ - 1)F_f`, and `t⁻²(D_{h,i}/D_h)(κ̂ - 1) = -D_{h,i}κ̂` at every `ϑ`, the zeros of `D_h`
  included (there `D_{h,i} = 0`), so the coefficients of the image are `δᵢ²u`. Off the origin of
  the cube some `ϑⱼ ∈ [-π, π] ∖ {0}` has `cos ϑⱼ < 1` (`gridSymbol_pos`).
* **No summable kernel** (`grid_jet_2_no_kernel`). Along `εeᵢ` the multiplier is `1`, along
  `εeⱼ`, `j ≠ i`, it is `0` (`diagHessSymbol_single`). A kernel `k` tested on `δ₀` gives an `F`
  with the coefficients of `δ₀`, so `F = 1` a.e. (uniqueness), and the multiplier has the
  coefficients `k` of the continuous series `K = ∑ k(n)e^{i⟨n,ϑ⟩}`; so it is `K` a.e., hence on
  the open punctured cube where both are continuous (`Measure.eqOn_open_of_ae_eq`), and it would
  tend to `K(0)` at `0`.
* **Clause (4)** (`grid_jet_4`). `T := gridMultiplierCLM Sᵢ`, `|Sᵢ| ≤ 2/h`. `Sᵢ² = -D_{h,i}` at
  every `ϑ` (`halfSampleSymbol_sq`, through `toIocMod`), which gives `T² = δᵢ²`; the kernel is in
  `ℓ²` by Parseval, `T` is convolution with it by `hasSum_gridCoeff_mul`, and on the axis
  `s_m = h⁻¹(sinc(π(m - 1/2)) - sinc(π(m + 1/2)))` (`halfSampleCoeff_eq_sinc`); both sinc
  sequences are square-summable (`summable_sinc_half_sq`), so each delay converges absolutely.
* **The root of (4)** (`grid_jet_5_root`). The square `s * s` is the coefficient sequence of
  `Sᵢ² = -D_{h,i}` (`gridCoeff_neg_axisSymbol`), and `|m||s_m| = (2/πh)m²/(m² - 1/4)`.

**Strengthening (2026-11-15).** `grid_jet_2`, `grid_jet_4` and `grid_jet_5_root` no longer take
`1 ≤ d`: the axis `i : Fin d` gives it (`i.pos`), and the proofs derive it there for
`discrete_helmholtz_kernel` and `grid_jet_4_kernel`. The node's print keeps `d ≥ 1` as its setting.
-/

set_option autoImplicit false

namespace Pyramids

open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology ENNReal ComplexConjugate

variable {d : ℕ}

/-! ## Helpers -/

theorem memℓp_two_ofReal {f : Zd d → ℝ} (hf : Memℓp f 2) :
    Memℓp (fun n => (f n : ℂ)) 2 := by
  refine memℓp_gen ?_
  refine (hf.summable (by norm_num)).congr fun n => ?_
  simp [Complex.norm_real]

theorem summable_sq_of_memℓp {w : Zd d → ℂ} (hw : Memℓp w 2) : Summable fun n => ‖w n‖ ^ 2 := by
  refine (hw.summable (by norm_num)).congr fun n => ?_
  rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The product of two square-summable sequences is summable. -/
theorem summable_mul_of_sq {ι : Type*} {a b : ι → ℂ} (ha : Summable fun k => ‖a k‖ ^ 2)
    (hb : Summable fun k => ‖b k‖ ^ 2) : Summable fun k => a k * b k := by
  refine Summable.of_norm_bounded ((ha.add hb).mul_left (1 / 2)) fun k => ?_
  rw [norm_mul]
  nlinarith [sq_nonneg (‖a k‖ - ‖b k‖)]

theorem secondDiff_ofReal (h : ℝ) (i : Fin d) (u : Zd d → ℝ) (n : Zd d) :
    ((secondDiff h i u n : ℝ) : ℂ) = secondDiff h i (fun n => (u n : ℂ)) n := by
  simp only [secondDiff, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

theorem axisSymbol_nonneg (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) : 0 ≤ axisSymbol h i θ := by
  unfold axisSymbol gcos
  have := Real.cos_le_one (θ i)
  have : 0 ≤ (h ^ 2)⁻¹ := by positivity
  nlinarith

theorem axisSymbol_le_gridSymbol (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) :
    axisSymbol h i θ ≤ gridSymbol h θ := by
  rw [(grid_jet_notation (d := d) h).2.1 θ]
  exact Finset.single_le_sum (fun j _ => axisSymbol_nonneg h j θ) (Finset.mem_univ i)

/-- **`-D_{h,i}` acts on the coefficients as `δᵢ²`.** -/
theorem gridCoeff_neg_axisSymbol_mul {F : (Fin d → ℝ) → ℂ}
    (hF : Integrable F (volume.restrict (phaseCube d))) (h : ℝ) (i : Fin d) (n : Zd d) :
    gridCoeff (fun θ => -((axisSymbol h i θ : ℝ) : ℂ) * F θ) n =
      secondDiff h i (gridCoeff F) n := by
  set c : ℂ := (((h ^ 2)⁻¹ : ℝ) : ℂ) with hc
  have hE : ∀ m : Zd d, Integrable (fun θ => cexp (((gphase θ m : ℝ) : ℂ) * I) * F θ)
      (volume.restrict (phaseCube d)) := fun m =>
    hF.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun θ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hpt : (fun θ => -((axisSymbol h i θ : ℝ) : ℂ) * F θ) = fun θ =>
      (c * (cexp (((gphase θ (zbasis i) : ℝ) : ℂ) * I) * F θ) + (-2 * c) * F θ) +
        c * (cexp (((gphase θ (-zbasis i) : ℝ) : ℂ) * I) * F θ) := by
    funext θ
    rw [gphase_neg, gphase_zbasis]
    simp only [hc, axisSymbol, gcos]
    push_cast
    rw [Complex.cos]
    ring_nf
  rw [hpt, gridCoeff_add
      (F := fun θ => c * (cexp (((gphase θ (zbasis i) : ℝ) : ℂ) * I) * F θ) + (-2 * c) * F θ)
      (G := fun θ => c * (cexp (((gphase θ (-zbasis i) : ℝ) : ℂ) * I) * F θ))
      (((hE _).const_mul c).add (hF.const_mul _)) ((hE _).const_mul c),
    gridCoeff_add (F := fun θ => c * (cexp (((gphase θ (zbasis i) : ℝ) : ℂ) * I) * F θ))
      (G := fun θ => (-2 * c) * F θ) ((hE _).const_mul c) (hF.const_mul _), gridCoeff_const_mul,
    gridCoeff_const_mul, gridCoeff_const_mul, gridCoeff_cexp_mul, gridCoeff_cexp_mul]
  simp only [secondDiff, Complex.real_smul, sub_neg_eq_add, hc]
  ring

/-! ## Clause (2), the multiplier relation -/

/-- **`prop:grid-jet`(2)**, the diagonal of the Hessian: `δᵢ²u = t⁻²Pᵢ(u - f)`, `Pᵢ` the operator
with multiplier `D_{h,i}/D_h` off the origin, where `D_h ≠ 0` and the multiplier lies in
`[0, 1]`. -/
theorem grid_jet_2 {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (f : Zd d → ℝ)
    (hf : Memℓp f 2) (i : Fin d) :
    IsGridMultiplier (fun θ => (((t ^ 2)⁻¹ * diagHessSymbol h i θ : ℝ) : ℂ))
        (fun n => ((kconv (discreteHelmholtz d h t) f n - f n : ℝ) : ℂ))
        (fun n => ((secondDiff h i (kconv (discreteHelmholtz d h t) f) n : ℝ) : ℂ)) ∧
    ∀ θ ∈ phaseCube d, θ ≠ 0 →
      gridSymbol h θ ≠ 0 ∧ diagHessSymbol h i θ ∈ Icc (0 : ℝ) 1 := by
  have hd : 1 ≤ d := i.pos
  obtain ⟨-, ⟨-, hκ, -⟩, hκF, -, -⟩ := discrete_helmholtz_kernel hd hh ht
  obtain ⟨Ff, hFf, hcf⟩ := exists_gridCoeff_eq _ (memℓp_two_ofReal hf)
  have hFfi := integrable_of_memLp_two hFf
  have hD0 : ∀ θ, 0 ≤ gridSymbol h θ := fun θ =>
    (axisSymbol_nonneg h i θ).trans (axisSymbol_le_gridSymbol h i θ)
  have hpos : ∀ θ, 0 < 1 + t ^ 2 * gridSymbol h θ := fun θ => by
    have := hD0 θ; positivity
  have hcont : Continuous fun θ : Fin d → ℝ => (1 + t ^ 2 * gridSymbol h θ)⁻¹ := by
    refine Continuous.inv₀ ?_ fun θ => (hpos θ).ne'
    unfold gridSymbol
    fun_prop
  -- the coefficients of `κ̂ F_f` are `κ * f`
  have hu : ∀ n, gridCoeff (fun θ => (((1 + t ^ 2 * gridSymbol h θ)⁻¹ : ℝ) : ℂ) * Ff θ) n =
      ((kconv (discreteHelmholtz d h t) f n : ℝ) : ℂ) := by
    intro n
    have := gridCoeff_gridFourier_mul hκ hFfi n
    simp only [hκF] at this
    rw [this, kconv, Complex.ofReal_tsum]
    congr 1
    funext m
    rw [hcf]
    push_cast
    ring
  have hrFi : Integrable (fun θ => (((1 + t ^ 2 * gridSymbol h θ)⁻¹ : ℝ) : ℂ) * Ff θ)
      (volume.restrict (phaseCube d)) :=
    hFfi.bdd_mul (c := 1) ((Complex.continuous_ofReal.comp hcont).aestronglyMeasurable)
      (Eventually.of_forall fun θ => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (hpos θ))]
        exact inv_le_one_of_one_le₀ (by nlinarith [hD0 θ, sq_nonneg t]))
  refine ⟨⟨fun θ => ((((1 + t ^ 2 * gridSymbol h θ)⁻¹ - 1 : ℝ)) : ℂ) * Ff θ, ?_, ?_, ?_⟩, ?_⟩
  · refine memLp_two_mul_of_bound (C := 1)
      ((Complex.continuous_ofReal.comp (hcont.sub continuous_const)).aestronglyMeasurable)
      (fun θ => ?_) hFf
    have h1 := hpos θ
    have h2 : (1 + t ^ 2 * gridSymbol h θ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by nlinarith [hD0 θ, sq_nonneg t])
    have h3 : 0 < (1 + t ^ 2 * gridSymbol h θ)⁻¹ := inv_pos.2 h1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  · intro n
    have hsplit : (fun θ => ((((1 + t ^ 2 * gridSymbol h θ)⁻¹ - 1 : ℝ)) : ℂ) * Ff θ) =
        fun θ => (((1 + t ^ 2 * gridSymbol h θ)⁻¹ : ℝ) : ℂ) * Ff θ - Ff θ := by
      funext θ; push_cast; ring
    rw [hsplit, gridCoeff_sub hrFi hFfi, hu, hcf]
    push_cast
    ring
  · intro n
    have hpt : (fun θ => (((t ^ 2)⁻¹ * diagHessSymbol h i θ : ℝ) : ℂ) *
        (((((1 + t ^ 2 * gridSymbol h θ)⁻¹ - 1 : ℝ)) : ℂ) * Ff θ)) =
        fun θ => -((axisSymbol h i θ : ℝ) : ℂ) *
          ((((1 + t ^ 2 * gridSymbol h θ)⁻¹ : ℝ) : ℂ) * Ff θ) := by
      funext θ
      have hreal : (t ^ 2)⁻¹ * diagHessSymbol h i θ * ((1 + t ^ 2 * gridSymbol h θ)⁻¹ - 1) =
          -axisSymbol h i θ * (1 + t ^ 2 * gridSymbol h θ)⁻¹ := by
        unfold diagHessSymbol
        have h1 := (hpos θ).ne'
        have ht2 : t ^ 2 ≠ 0 := by positivity
        by_cases hD : gridSymbol h θ = 0
        · have hA : axisSymbol h i θ = 0 := le_antisymm
            (hD ▸ axisSymbol_le_gridSymbol h i θ) (axisSymbol_nonneg h i θ)
          simp [hD, hA]
        · field_simp
          ring
      rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
      push_cast
      ring
    beta_reduce
    rw [hpt, gridCoeff_neg_axisSymbol_mul hrFi, secondDiff_ofReal]
    congr 1
    funext m
    exact hu m
  · intro θ hθ hθ0
    obtain ⟨j, hj⟩ : ∃ j, θ j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hθ0 (funext hc)
    have hjmem := hθ j (mem_univ j)
    have hcos : Real.cos (θ j) < 1 := by
      refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => hj ?_
      exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hjmem.1, Real.pi_pos])
        (by linarith [hjmem.2, Real.pi_pos])).1 h1
    have hAj : 0 < axisSymbol h j θ := by
      unfold axisSymbol gcos
      have : 0 < (h ^ 2)⁻¹ := by positivity
      nlinarith
    have hDpos : 0 < gridSymbol h θ := hAj.trans_le (axisSymbol_le_gridSymbol h j θ)
    refine ⟨hDpos.ne', div_nonneg (axisSymbol_nonneg h i θ) hDpos.le, ?_⟩
    exact div_le_one_of_le₀ (axisSymbol_le_gridSymbol h i θ) hDpos.le

/-! ## Clause (2), the missing kernel -/

/-- `D_h > 0` at a point of `[-π, π]^d` other than the origin. -/
theorem gridSymbol_pos {h : ℝ} (hh : h ≠ 0) {θ : Fin d → ℝ}
    (hθ : ∀ j, θ j ∈ Icc (-Real.pi) Real.pi) (h0 : θ ≠ 0) : 0 < gridSymbol h θ := by
  obtain ⟨j, hj⟩ : ∃ j, θ j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  have hjmem := hθ j
  have hcos : Real.cos (θ j) < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => hj ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hjmem.1, Real.pi_pos])
      (by linarith [hjmem.2, Real.pi_pos])).1 h1
  have hAj : 0 < axisSymbol h j θ := by
    unfold axisSymbol gcos
    have : 0 < (h ^ 2)⁻¹ := by positivity
    nlinarith
  exact hAj.trans_le (axisSymbol_le_gridSymbol h j θ)

theorem diagHessSymbol_mem_Icc (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) :
    diagHessSymbol h i θ ∈ Icc (0 : ℝ) 1 := by
  unfold diagHessSymbol
  rcases (axisSymbol_nonneg h i θ).trans (axisSymbol_le_gridSymbol h i θ) |>.eq_or_lt with hD | hD
  · rw [← hD, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨div_nonneg (axisSymbol_nonneg h i θ) hD.le,
      div_le_one_of_le₀ (axisSymbol_le_gridSymbol h i θ) hD.le⟩

theorem continuous_axisSymbol (h : ℝ) (i : Fin d) : Continuous (axisSymbol h i) := by
  unfold axisSymbol gcos
  fun_prop

theorem continuous_gridSymbol (h : ℝ) : Continuous (gridSymbol (d := d) h) := by
  unfold gridSymbol
  fun_prop

/-- Along the `l`-th axis near `0`, the multiplier `D_{h,i}/D_h` is `1` if `l = i`, else `0`. -/
theorem diagHessSymbol_single {h : ℝ} (hh : h ≠ 0) (i l : Fin d) {ε : ℝ} (hε : ε ≠ 0)
    (hε' : |ε| < Real.pi) :
    diagHessSymbol h i (Pi.single l ε) = if l = i then 1 else 0 := by
  have hcos : Real.cos ε < 1 := by
    refine lt_of_le_of_ne (Real.cos_le_one _) fun h1 => hε ?_
    exact (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [neg_abs_le ε, Real.pi_pos])
      (by linarith [le_abs_self ε, Real.pi_pos])).1 h1
  have hg : 0 < gcos ε := by unfold gcos; linarith
  have hax : ∀ j, axisSymbol h j (Pi.single l ε) = if j = l then (h ^ 2)⁻¹ * gcos ε else 0 := by
    intro j
    unfold axisSymbol
    by_cases hj : j = l
    · subst hj; simp
    · simp [hj, gcos]
  have hD : gridSymbol h (Pi.single l ε) = (h ^ 2)⁻¹ * gcos ε := by
    rw [(grid_jet_notation (d := d) h).2.1, Finset.sum_eq_single l (fun j _ hj => by
      rw [hax, if_neg hj]) (by simp), hax, if_pos rfl]
  unfold diagHessSymbol
  rw [hD, hax]
  have hpos : 0 < (h ^ 2)⁻¹ * gcos ε := by positivity
  by_cases hl : l = i
  · rw [if_pos hl.symm, if_pos hl, div_self hpos.ne']
  · rw [if_neg (Ne.symm hl), if_neg hl, zero_div]

/-- **`prop:grid-jet`(2)**, for `d ≥ 2`: the multiplier `D_{h,i}/D_h` has no continuous extension
to `ϑ = 0`, and `Pᵢ` is convolution with no summable kernel. -/
theorem grid_jet_2_no_kernel (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    (¬ ∃ L : ℝ, Tendsto (diagHessSymbol h i) (𝓝[≠] 0) (𝓝 L)) ∧
    ¬ ∃ k : Zd d → ℂ, Summable (fun n => ‖k n‖) ∧
      ∀ w : Zd d → ℝ, Memℓp w 2 →
        IsGridMultiplier (fun θ => ((diagHessSymbol h i θ : ℝ) : ℂ)) (fun n => (w n : ℂ))
          (fun n => ∑' m, k m * (w (n - m) : ℂ)) := by
  have hnolim : ¬ ∃ L : ℝ, Tendsto (diagHessSymbol h i) (𝓝[≠] 0) (𝓝 L) := by
    rintro ⟨L, hL⟩
    obtain ⟨j, hji⟩ : ∃ j : Fin d, j ≠ i := by
      by_contra hc
      push Not at hc
      have : Fintype.card (Fin d) ≤ 1 := Fintype.card_le_one_iff.2 fun a b => by
        rw [hc a, hc b]
      simp at this
      omega
    have hpath : ∀ l : Fin d,
        Tendsto (fun ε : ℝ => (Pi.single l ε : Fin d → ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      intro l
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : Continuous fun ε : ℝ => (Pi.single l ε : Fin d → ℝ) := by
          refine continuous_pi fun j => ?_
          by_cases hj : j = l
          · subst hj; simp only [Pi.single_eq_same]; exact continuous_id
          · simpa [Pi.single_eq_of_ne hj] using continuous_const
        have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
        simpa using this
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simpa [Pi.single_eq_zero_iff] using hε
    have hev : ∀ l : Fin d, ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
        diagHessSymbol h i (Pi.single l ε) = if l = i then 1 else 0 := by
      intro l
      have hsmall : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| < Real.pi := by
        have : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| < Real.pi := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos] with ε hε
          simpa [Real.dist_eq] using hε
        exact nhdsWithin_le_nhds this
      filter_upwards [hsmall, self_mem_nhdsWithin] with ε h1 h2
      exact diagHessSymbol_single hh.ne' i l h2 h1
    have e1 : L = 1 := by
      refine tendsto_nhds_unique (hL.comp (hpath i)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev i] with ε hε
      simp [hε]
    have e0 : L = 0 := by
      refine tendsto_nhds_unique (hL.comp (hpath j)) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hev j] with ε hε
      simp [hε, hji]
    rw [e1] at e0
    exact one_ne_zero e0
  refine ⟨hnolim, ?_⟩
  rintro ⟨k, hk, hmult⟩
  have hδ : Memℓp (deltaZ (d := d)) 2 := by
    refine memℓp_gen ((hasSum_ite_eq (0 : Zd d) (1 : ℝ)).summable.congr fun n => ?_)
    by_cases hn : n = 0 <;> simp [deltaZ, hn]
  obtain ⟨F, hF, hFc, hmF⟩ := hmult deltaZ hδ
  set m : (Fin d → ℝ) → ℂ := fun θ => ((diagHessSymbol h i θ : ℝ) : ℂ) with hmdef
  set K : (Fin d → ℝ) → ℂ := fun θ => ∑' j, k j * cexp (((gphase θ j : ℝ) : ℂ) * I) with hKdef
  have hmeas : Continuous (fun θ : Fin d → ℝ => (axisSymbol h i θ, gridSymbol h θ)) :=
    (continuous_axisSymbol h i).prodMk (continuous_gridSymbol h)
  have hmm : AEStronglyMeasurable m (volume.restrict (phaseCube d)) := by
    have : Measurable fun θ => diagHessSymbol h i θ :=
      (continuous_axisSymbol h i).measurable.div (continuous_gridSymbol h).measurable
    exact (Complex.continuous_ofReal.measurable.comp this).aestronglyMeasurable
  have hmb : ∀ θ, ‖m θ‖ ≤ 1 := fun θ => by
    have := diagHessSymbol_mem_Icc h i θ
    simp only [hmdef, Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, this.2]
  have hm_int : Integrable m (volume.restrict (phaseCube d)) :=
    Integrable.of_bound hmm 1 (Eventually.of_forall hmb)
  have hKc : Continuous K :=
    continuous_tsum (fun j => by fun_prop) hk fun j θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hterm : ∀ θ j, ‖k j * cexp (((gphase θ j : ℝ) : ℂ) * I)‖ = ‖k j‖ := fun θ j => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hK_int : Integrable K (volume.restrict (phaseCube d)) :=
    Integrable.of_bound hKc.aestronglyMeasurable (∑' j, ‖k j‖) (Eventually.of_forall fun θ => by
      have hs : Summable fun j => ‖k j * cexp (((gphase θ j : ℝ) : ℂ) * I)‖ :=
        hk.congr fun j => (hterm θ j).symm
      calc ‖K θ‖ ≤ ∑' j, ‖k j * cexp (((gphase θ j : ℝ) : ℂ) * I)‖ := norm_tsum_le_tsum_norm hs
        _ = ∑' j, ‖k j‖ := tsum_congr (hterm θ))
  have hF1 : F =ᵐ[volume.restrict (phaseCube d)] fun _ => (1 : ℂ) :=
    ae_eq_of_gridCoeff_eq (integrable_of_memLp_two hF) (integrable_const _) fun n => by
      rw [hFc, gridCoeff_one]; simp only [deltaZ]; split_ifs <;> simp
  have hcm : ∀ n, gridCoeff m n = k n := by
    intro n
    have h1 : gridCoeff (fun θ => m θ * F θ) n = gridCoeff m n := by
      refine congrFun (gridCoeff_congr_ae ?_) n
      filter_upwards [hF1] with θ hθ
      rw [hθ, mul_one]
    rw [← h1, hmF n]
    dsimp only
    rw [tsum_eq_single n fun j hj => by simp [deltaZ, sub_eq_zero, Ne.symm hj]]
    simp [deltaZ]
  have hae : m =ᵐ[volume.restrict (phaseCube d)] K :=
    ae_eq_of_gridCoeff_eq hm_int hK_int fun n => by rw [hcm, hKdef, gridCoeff_tsum hk]
  set V : Set (Fin d → ℝ) := Set.univ.pi fun _ => Ioo (-Real.pi) Real.pi with hV
  have hVo : IsOpen V := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hV0 : V ∈ 𝓝 (0 : Fin d → ℝ) :=
    hVo.mem_nhds fun j _ => ⟨by simp [Real.pi_pos], by simp [Real.pi_pos]⟩
  set U : Set (Fin d → ℝ) := {0}ᶜ ∩ V with hU
  have hUo : IsOpen U := isOpen_compl_singleton.inter hVo
  have hUsub : U ⊆ phaseCube d := fun θ hθ j _ => Ioo_subset_Icc_self (hθ.2 j (mem_univ j))
  have hmcont : ContinuousOn m U := by
    refine Complex.continuous_ofReal.comp_continuousOn ?_
    refine (continuous_axisSymbol h i).continuousOn.div (continuous_gridSymbol h).continuousOn
      fun θ hθ => (gridSymbol_pos hh.ne' (fun j => Ioo_subset_Icc_self (hθ.2 j (mem_univ j)))
        hθ.1).ne'
  have heq : EqOn m K U :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae_restrict_of_subset hUsub hae) hUo hmcont
      hKc.continuousOn
  apply hnolim
  refine ⟨(K 0).re, ?_⟩
  have hre : Tendsto (fun θ => (K θ).re) (𝓝[≠] 0) (𝓝 (K 0).re) :=
    ((Complex.continuous_re.comp hKc).tendsto 0).mono_left nhdsWithin_le_nhds
  refine hre.congr' ?_
  filter_upwards [inter_mem_nhdsWithin ({0}ᶜ : Set (Fin d → ℝ)) hV0] with θ hθ
  rw [← heq hθ, hmdef, Complex.ofReal_re]

/-! ## Clause (4), the operator -/

theorem halfSampleSymbol_ae_eq (h : ℝ) (i : Fin d) :
    halfSampleSymbol h i =ᵐ[volume.restrict (phaseCube d)]
      fun θ => 2 * I * ((h⁻¹ * Real.sin (θ i / 2) : ℝ) : ℂ) := by
  filter_upwards [ae_mem_phaseCubeIoc] with θ hθ
  have hi := hθ i (mem_univ i)
  simp only [halfSampleSymbol]
  rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨hi.1, by linarith [hi.2]⟩]

theorem aestronglyMeasurable_halfSampleSymbol (h : ℝ) (i : Fin d) :
    AEStronglyMeasurable (halfSampleSymbol h i) (volume.restrict (phaseCube d)) :=
  (Continuous.aestronglyMeasurable (by fun_prop)).congr (halfSampleSymbol_ae_eq h i).symm

theorem norm_halfSampleSymbol_le {h : ℝ} (hh : 0 < h) (i : Fin d) (θ : Fin d → ℝ) :
    ‖halfSampleSymbol h i θ‖ ≤ 2 * h⁻¹ := by
  have hs := Real.abs_sin_le_one (toIocMod Real.two_pi_pos (-Real.pi) (θ i) / 2)
  have e : ‖halfSampleSymbol h i θ‖ =
      2 * (h⁻¹ * |Real.sin (toIocMod Real.two_pi_pos (-Real.pi) (θ i) / 2)|) := by
    simp only [halfSampleSymbol, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      mul_one, abs_of_pos (inv_pos.2 hh)]
    norm_num
  rw [e]
  have := inv_pos.2 hh
  nlinarith

theorem memLp_halfSampleSymbol {h : ℝ} (hh : 0 < h) (i : Fin d) :
    MemLp (halfSampleSymbol h i) 2 (volume.restrict (phaseCube d)) :=
  MemLp.of_bound (aestronglyMeasurable_halfSampleSymbol h i) (2 * h⁻¹)
    (Eventually.of_forall (norm_halfSampleSymbol_le hh i))

/-- **`S_i² = -D_{h,i}`** at every `ϑ`. -/
theorem halfSampleSymbol_sq (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) :
    halfSampleSymbol h i θ * halfSampleSymbol h i θ = -((axisSymbol h i θ : ℝ) : ℂ) := by
  set y := toIocMod Real.two_pi_pos (-Real.pi) (θ i) with hy
  have hθ : θ i = y + (toIocDiv Real.two_pi_pos (-Real.pi) (θ i) : ℝ) * (2 * Real.pi) := by
    rw [hy, ← zsmul_eq_mul, toIocMod_add_toIocDiv_zsmul]
  have hc : Real.cos (θ i) = Real.cos y := by rw [hθ, Real.cos_add_int_mul_two_pi]
  have h2 : Real.cos y = 1 - 2 * Real.sin (y / 2) ^ 2 := by
    have := Real.cos_two_mul (y / 2)
    rw [show 2 * (y / 2) = y by ring, Real.cos_sq'] at this
    linarith
  have hreal : axisSymbol h i θ = 4 * (h⁻¹ * Real.sin (y / 2)) ^ 2 := by
    simp only [axisSymbol, gcos, hc, h2]
    ring
  simp only [halfSampleSymbol, ← hy]
  rw [hreal]
  push_cast
  linear_combination (4 * ((h : ℂ)⁻¹ * Complex.sin ((y : ℂ) / 2)) ^ 2) * Complex.I_sq

/-- `s_m = h⁻¹(sinc(π(m - 1/2)) - sinc(π(m + 1/2)))`. -/
theorem halfSampleCoeff_eq_sinc (h : ℝ) (m : ℤ) :
    halfSampleCoeff h m = h⁻¹ * (Real.sinc (Real.pi * (m - 1 / 2)) -
      Real.sinc (Real.pi * (m - (-1 / 2)))) := by
  have hm1 : (m : ℝ) - 1 / 2 ≠ 0 := sub_ne_zero.2 (intCast_ne_half m)
  have hm2 : (m : ℝ) + 1 / 2 ≠ 0 := by
    intro h0
    apply intCast_ne_half (-m)
    push_cast
    linarith
  have hπ := Real.pi_pos
  have e1 : Real.sin (Real.pi * (m - 1 / 2)) = -(-1 : ℝ) ^ m := by
    rw [show Real.pi * (m - 1 / 2) = m * Real.pi - Real.pi / 2 by ring, Real.sin_sub_pi_div_two,
      Real.cos_int_mul_pi]
  have e2 : Real.sin (Real.pi * (m - (-1 / 2))) = (-1 : ℝ) ^ m := by
    rw [show Real.pi * (m - (-1 / 2)) = m * Real.pi + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, Real.cos_int_mul_pi]
  have hm2' : (m : ℝ) - (-1 / 2) ≠ 0 := fun h0 => hm2 (by linarith)
  have h1' : (-1 + (m : ℝ) * 2) ≠ 0 := fun h0 => hm1 (by linarith)
  have h2' : (1 + (m : ℝ) * 2) ≠ 0 := fun h0 => hm2 (by linarith)
  rw [Real.sinc_of_ne_zero (mul_ne_zero hπ.ne' hm1),
    Real.sinc_of_ne_zero (mul_ne_zero hπ.ne' hm2'), e1, e2]
  have hq : (m : ℝ) ^ 2 - 1 / 4 ≠ 0 := by
    rw [show (m : ℝ) ^ 2 - 1 / 4 = ((m : ℝ) - 1 / 2) * ((m : ℝ) + 1 / 2) by ring]
    exact mul_ne_zero hm1 hm2
  have key : (m : ℝ) / ((m : ℝ) ^ 2 - 1 / 4) =
      (1 / ((m : ℝ) - 1 / 2) + 1 / ((m : ℝ) - (-1 / 2))) / 2 := by
    rw [div_add_div _ _ hm1 hm2', div_div, div_eq_div_iff hq (mul_ne_zero
      (mul_ne_zero hm1 hm2') two_ne_zero)]
    ring
  unfold halfSampleCoeff
  rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0), key]
  set A := (m : ℝ) - 1 / 2
  set B := (m : ℝ) - (-1 / 2)
  ring_nf

/-- `|sinc(π(m ∓ 1/2))|² ≤ 4/(π²m²)` for `m ≠ 0`, so the sequence is square-summable. -/
theorem summable_sinc_half_sq {a : ℝ} (ha : a = 1 / 2 ∨ a = -1 / 2) :
    Summable fun m : ℤ => ‖((Real.sinc (Real.pi * (m - a)) : ℝ) : ℂ)‖ ^ 2 := by
  have hg : Summable fun m : ℤ => 4 / Real.pi ^ 2 * (1 / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow.2 (by norm_num)).mul_left _
  refine Summable.of_norm_bounded_eventually hg ?_
  filter_upwards [eventually_cofinite_ne 0] with m hm
  have hπ := Real.pi_pos
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have hq : (m : ℝ) ^ 2 / 4 ≤ ((m : ℝ) - a) ^ 2 := by
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
    rcases ha with rfl | rfl
    · rcases le_or_gt (m : ℝ) 0 with h0 | h0
      · nlinarith
      · have : (1 : ℝ) ≤ m := by
          have := abs_of_pos h0; rw [this] at hm1; exact hm1
        nlinarith
    · rcases le_or_gt (m : ℝ) 0 with h0 | h0
      · have : (m : ℝ) ≤ -1 := by
          have := abs_of_nonpos h0; rw [this] at hm1; linarith
        nlinarith
      · nlinarith
  have hma : (m : ℝ) - a ≠ 0 := by
    intro h0
    rw [h0] at hq
    have : 0 < (m : ℝ) ^ 2 := by positivity
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sinc_of_ne_zero (mul_ne_zero hπ.ne' hma), div_pow]
  have hs := Real.sin_sq_le_one (Real.pi * (m - a))
  have hden : 0 < (Real.pi * ((m : ℝ) - a)) ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
  calc Real.sin (Real.pi * (m - a)) ^ 2 ≤ 1 := hs
    _ ≤ 4 / Real.pi ^ 2 * (1 / (m : ℝ) ^ 2) * (Real.pi * ((m : ℝ) - a)) ^ 2 := by
      rw [show 4 / Real.pi ^ 2 * (1 / (m : ℝ) ^ 2) * (Real.pi * ((m : ℝ) - a)) ^ 2 =
        4 * ((m : ℝ) - a) ^ 2 / (m : ℝ) ^ 2 by field_simp, le_div_iff₀ hm2]
      linarith

theorem zsmul_zbasis_injective (i : Fin d) :
    Function.Injective fun m : ℤ => m • zbasis (d := d) i :=
  fun a b hab => by
    have := congrFun hab i
    simp only at this
    rw [zsmul_zbasis_apply, zsmul_zbasis_apply] at this
    simpa using this

/-- **`prop:grid-jet`(4)**, the operator: the multiplier `Sᵢ` defines a bounded operator on
`ℓ²(ℤ^d)` whose square is `δᵢ²`; its kernel `s`, the inverse Fourier coefficients of `Sᵢ`, is in
`ℓ²`, the operator is convolution with `s`, and it is the half-sample difference
`h⁻¹(τ_{1/2} - τ_{-1/2})` through band-limited interpolation. -/
theorem grid_jet_4 {h : ℝ} (hh : 0 < h) (i : Fin d) :
    ∃ T : ell2C d →L[ℂ] ell2C d,
      (∀ w : ell2C d, IsGridMultiplier (halfSampleSymbol h i) ⇑w ⇑(T w)) ∧
      (∀ (w : ell2C d) (n : Zd d), T (T w) n = secondDiff h i (⇑w) n) ∧
      Memℓp (halfSampleKernel h i) 2 ∧
      (∀ (w : ell2C d) (n : Zd d),
        Summable (fun k => halfSampleKernel h i k * w (n - k)) ∧
        T w n = ∑' k, halfSampleKernel h i k * w (n - k)) ∧
      ∀ (w : ell2C d) (n : Zd d),
        Summable (fun m : ℤ =>
          ((Real.sinc (Real.pi * (m - 1 / 2)) : ℝ) : ℂ) * w (n - m • zbasis i)) ∧
        Summable (fun m : ℤ =>
          ((Real.sinc (Real.pi * (m - (-1 / 2))) : ℝ) : ℂ) * w (n - m • zbasis i)) ∧
        T w n = ((h⁻¹ : ℝ) : ℂ) * (bandDelay i (1 / 2) (⇑w) n - bandDelay i (-1 / 2) (⇑w) n) := by
  have hSm := aestronglyMeasurable_halfSampleSymbol h i
  have hSC := norm_halfSampleSymbol_le hh i
  have hSL := memLp_halfSampleSymbol hh i
  set T := gridMultiplierCLM (halfSampleSymbol h i) hSm (2 * h⁻¹) hSC with hT
  have hconv : ∀ (w : ell2C d) (n : Zd d),
      HasSum (fun k => halfSampleKernel h i k * w (n - k)) (T w n) := by
    intro w n
    obtain ⟨F, hF, hFw⟩ := exists_gridCoeff_eq _ (lp.memℓp w)
    rw [hT, gridMultiplierCLM_apply _ hSm _ hSC w hF hFw n]
    have := hasSum_gridCoeff_mul hSL hF n
    simpa only [hFw, halfSampleKernel] using this
  have hd : 1 ≤ d := i.pos
  obtain ⟨-, hax, -, hval, -, -⟩ := grid_jet_4_kernel hd hh i
  refine ⟨T, fun w => isGridMultiplier_gridMultiplierCLM _ hSm _ hSC w, fun w n => ?_,
    memℓp_gridCoeff hSL, fun w n => ⟨(hconv w n).summable, (hconv w n).tsum_eq.symm⟩,
    fun w n => ?_⟩
  · obtain ⟨F, hF, hFw⟩ := exists_gridCoeff_eq _ (lp.memℓp w)
    have hSF : MemLp (fun θ => halfSampleSymbol h i θ * F θ) 2 (volume.restrict (phaseCube d)) :=
      memLp_two_mul_of_bound hSm hSC hF
    have h1 : ∀ n, gridCoeff (fun θ => halfSampleSymbol h i θ * F θ) n = T w n := fun n =>
      (gridMultiplierCLM_apply _ hSm _ hSC w hF hFw n).symm
    rw [hT, gridMultiplierCLM_apply _ hSm _ hSC (T w) hSF h1 n]
    have hpt : (fun θ => halfSampleSymbol h i θ * (halfSampleSymbol h i θ * F θ)) =
        fun θ => -((axisSymbol h i θ : ℝ) : ℂ) * F θ := by
      funext θ
      rw [← mul_assoc, halfSampleSymbol_sq]
    rw [hpt, gridCoeff_neg_axisSymbol_mul (integrable_of_memLp_two hF)]
    congr 1
    funext m
    exact hFw m
  · have hw2 : Summable fun k => ‖w k‖ ^ 2 := summable_sq_of_memℓp (lp.memℓp w)
    have hinj : Function.Injective fun m : ℤ => n - m • zbasis (d := d) i := fun a b hab =>
      zsmul_zbasis_injective i (sub_right_injective hab)
    have hwax : Summable fun m : ℤ => ‖w (n - m • zbasis i)‖ ^ 2 := hw2.comp_injective hinj
    have hA := summable_mul_of_sq (summable_sinc_half_sq (Or.inl rfl)) hwax
    have hB := summable_mul_of_sq (summable_sinc_half_sq (Or.inr rfl)) hwax
    refine ⟨hA, hB, ?_⟩
    rw [← (hconv w n).tsum_eq, ← (zsmul_zbasis_injective i).tsum_eq (f := fun k =>
      halfSampleKernel h i k * w (n - k)) (fun k hk => ?_)]
    · simp only [bandDelay, RCLike.ofReal_eq_complex_ofReal]
      rw [← hA.tsum_sub hB, ← tsum_mul_left]
      congr 1
      funext m
      rw [hval m]
      have := halfSampleCoeff_eq_sinc h m
      unfold halfSampleCoeff at this
      rw [this]
      push_cast
      ring
    · obtain ⟨m, hm⟩ := hax k (left_ne_zero_of_mul hk)
      exact ⟨m, hm.symm⟩

/-! ## Clause (5), the root of (4) -/

/-- **The coefficients of `-D_{h,i}`** are the kernel of `δᵢ²`. -/
theorem gridCoeff_neg_axisSymbol (h : ℝ) (i : Fin d) (n : Zd d) :
    gridCoeff (fun θ => -((axisSymbol h i θ : ℝ) : ℂ)) n = ((secondDiffKernel h i n : ℝ) : ℂ) := by
  have := gridCoeff_neg_axisSymbol_mul (F := fun _ => (1 : ℂ)) (integrable_const _) h i n
  simp only [mul_one] at this
  rw [this]
  simp only [secondDiff, gridCoeff_one, secondDiffKernel, deltaZ, add_eq_zero_iff_eq_neg,
    sub_eq_zero, Complex.real_smul]
  push_cast
  split_ifs <;> push_cast <;> ring

/-- **`prop:grid-jet`(5)**, the root of (4): read as a real kernel it is carried by the `i`-th
axis, square-summable, a square root of `δᵢ²`, and `|m||s(meᵢ)| → 2/(πh)`. -/
theorem grid_jet_5_root {h : ℝ} (hh : 0 < h) (i : Fin d) :
    IsAxisCarried i (fun n => (halfSampleKernel h i n).re) ∧
    Summable (fun m : ℤ => (halfSampleKernel h i (m • zbasis i)).re ^ 2) ∧
    kconv (fun n => (halfSampleKernel h i n).re) (fun n => (halfSampleKernel h i n).re) =
      secondDiffKernel h i ∧
    Tendsto (fun m : ℤ => |(m : ℝ)| * |(halfSampleKernel h i (m • zbasis i)).re|) cofinite
      (𝓝 (2 / (Real.pi * h))) := by
  have hd : 1 ≤ d := i.pos
  obtain ⟨him, hax, -, hval, -, -⟩ := grid_jet_4_kernel hd hh i
  have hre : ∀ n, (((halfSampleKernel h i n).re : ℝ) : ℂ) = halfSampleKernel h i n :=
    fun n => Complex.ext (by simp) (by simp [him n])
  have hSL := memLp_halfSampleSymbol hh i
  have hs2 : Summable fun n => ‖halfSampleKernel h i n‖ ^ 2 :=
    summable_sq_of_memℓp (memℓp_gridCoeff hSL)
  refine ⟨fun n hn => hax n fun h0 => hn (by simp [h0]), ?_, ?_, ?_⟩
  · refine ((hs2.comp_injective (zsmul_zbasis_injective i)).of_nonneg_of_le
      (fun m => sq_nonneg _) fun m => ?_)
    simp only [Function.comp_apply]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  · funext n
    have h1 := hasSum_gridCoeff_mul hSL hSL n
    have h2 : gridCoeff (fun θ => halfSampleSymbol h i θ * halfSampleSymbol h i θ) n =
        ((secondDiffKernel h i n : ℝ) : ℂ) := by
      rw [show (fun θ => halfSampleSymbol h i θ * halfSampleSymbol h i θ) =
          fun θ => -((axisSymbol h i θ : ℝ) : ℂ) from
          funext fun θ => halfSampleSymbol_sq h i θ, gridCoeff_neg_axisSymbol]
    rw [h2] at h1
    have h3 : HasSum (fun m => (halfSampleKernel h i m).re * (halfSampleKernel h i (n - m)).re)
        (secondDiffKernel h i n) := by
      rw [← Complex.hasSum_ofReal]
      convert h1 using 1
      funext m
      push_cast
      rw [hre, hre]
      rfl
    exact h3.tsum_eq
  · have hx : Tendsto (fun m : ℤ => |(m : ℝ)|) cofinite atTop := by
      have := tendsto_norm_cocompact_atTop.comp Int.tendsto_coe_cofinite
      simpa [Function.comp_def, Real.norm_eq_abs] using this
    have hφ : Tendsto (fun x : ℝ => 2 / (Real.pi * h) * (1 - 1 / 4 * (x⁻¹) ^ 2)⁻¹) atTop
        (𝓝 (2 / (Real.pi * h))) := by
      have h0 : Tendsto (fun x : ℝ => (1 - 1 / 4 * (x⁻¹) ^ 2)⁻¹) atTop
          (𝓝 ((1 - 1 / 4 * (0 : ℝ) ^ 2)⁻¹)) :=
        (tendsto_const_nhds.sub (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.pow 2))).inv₀
          (by norm_num)
      simpa using h0.const_mul (2 / (Real.pi * h))
    refine (hφ.comp hx).congr' ?_
    filter_upwards [eventually_cofinite_ne 0] with m hm
    simp only [Function.comp_apply]
    rw [hval m, Complex.ofReal_re]
    have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
    have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
      nlinarith [sq_abs (m : ℝ)]
    have hq : 0 < (m : ℝ) ^ 2 - 1 / 4 := by linarith
    have hπh : 0 < 2 / (Real.pi * h) := by positivity
    rw [abs_mul, abs_mul, abs_neg_one_zpow, one_mul, abs_of_pos hπh, abs_div,
      abs_of_pos hq, inv_pow, sq_abs]
    field_simp
    rw [sq_abs]

end Pyramids
