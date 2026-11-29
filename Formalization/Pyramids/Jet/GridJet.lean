/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.DiscreteHelmholtz
import Pyramids.Defs.Jet
import Pyramids.Line.KconvBdd
import Mathlib.Analysis.PSeries

/-!
# `prop:grid-jet`: the second-order jet on the grid, the elementary clauses

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:grid-jet`. Phase 5, wave 1d.

Four of the node's ten declarations are proved here, with no Fourier analysis on the phase cube;
the other six read it (Parseval, Riesz–Fischer, and the uniqueness of the coefficients of an
integrable function, `Pyramids.Fourier.Torus`) and are proved in `Jet/GridJetFourier.lean` and
`Jet/GridJetDecay.lean` (wave 3b).

* **The notation** (`grid_jet_notation`). `Δ_h = ∑ᵢ δᵢ²` and `D_h = ∑ᵢ D_{h,i}` are the
  distributivity of `h⁻²` over the sum. The kernel of `δᵢ²` has three atoms, so its transform is
  `h⁻²(e^{iϑᵢ} - 2 + e^{-iϑᵢ}) = -h⁻²g(ϑᵢ)`.
* **Clause (1)** (`grid_jet_1`). An `ℓ²` sequence is bounded, so `κ_t * f` converges absolutely at
  every point. Written as `f * κ_t`, the finite stencil `Δ_h` passes onto `κ_t`
  (`gridLap_kconv_right`), and `(1 - t²Δ_h)κ_t = δ₀` (`discrete_helmholtz_kernel`) gives
  `Δ_h u = t⁻²(f * κ_t - f * δ₀) = t⁻²(u - f)`.
* **Clause (3)** (`grid_jet_3`). For a summable real `s`, the transform of `s * s` is `ŝ²`
  (`gridFourier_kconv`). At `ϑ = πeᵢ` the phase `e^{iπnᵢ} = (-1)^{nᵢ}` is real, so `ŝ(πeᵢ)` is
  real and its square is `≥ 0`, while the symbol of `δᵢ²` there is `-h⁻²g(π) = -4h⁻² < 0`.
-/

namespace Pyramids

open MeasureTheory Set Filter Complex

variable {d : ℕ}

/-! ## The notation -/

theorem secondDiffKernel_term (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) (n : Zd d) :
    ((secondDiffKernel h i n : ℝ) : ℂ) * cexp ((gphase θ n : ℂ) * I) =
      (if n = zbasis i then (((h ^ 2)⁻¹ : ℝ) : ℂ) * cexp ((θ i : ℂ) * I) else 0) +
      (if n = 0 then -2 * (((h ^ 2)⁻¹ : ℝ) : ℂ) else 0) +
      (if n = -zbasis i then (((h ^ 2)⁻¹ : ℝ) : ℂ) * cexp (-(θ i : ℂ) * I) else 0) := by
  have hne : zbasis i ≠ -zbasis i := zbasis_ne_neg i
  have hz : zbasis i ≠ (0 : Zd d) := by
    intro h0
    have := congrFun h0 i
    simp [zbasis] at this
  have hz' : -zbasis i ≠ (0 : Zd d) := by
    intro h0
    exact hz (neg_eq_zero.1 h0)
  unfold secondDiffKernel deltaZ
  by_cases h1 : n = zbasis i
  · subst h1
    simp [hne, hz, gphase_zbasis]
  by_cases h2 : n = -zbasis i
  · subst h2
    simp [hne.symm, hz', gphase_neg, gphase_zbasis]
  by_cases h3 : n = 0
  · subst h3
    simp [gphase, h1, h2]
    ring
  · simp [h1, h2, h3]

/-- **`prop:grid-jet`, the notation**: `Δ_h = Σᵢ δᵢ²`, `D_h = Σᵢ D_{h,i}`, and the symbol of
`δᵢ²` (the transform of its kernel) is `-D_{h,i}`. -/
theorem grid_jet_notation (h : ℝ) :
    (∀ (u : Zd d → ℝ) (n : Zd d), gridLap h u n = ∑ i, secondDiff h i u n) ∧
    (∀ θ : Fin d → ℝ, gridSymbol h θ = ∑ i, axisSymbol h i θ) ∧
    ∀ (i : Fin d) (θ : Fin d → ℝ),
      gridFourier (secondDiffKernel h i) θ = -((axisSymbol h i θ : ℝ) : ℂ) := by
  refine ⟨fun u n => ?_, fun θ => ?_, fun i θ => ?_⟩
  · simp only [gridLap, secondDiff, smul_eq_mul, Finset.mul_sum]
  · simp only [gridSymbol, axisSymbol, gcos, Finset.mul_sum]
  · rw [gridFourier_eq]
    simp_rw [secondDiffKernel_term]
    have s1 := (hasSum_ite_eq (zbasis i) ((((h ^ 2)⁻¹ : ℝ) : ℂ) * cexp ((θ i : ℂ) * I))).summable
    have s2 := (hasSum_ite_eq (0 : Zd d) (-2 * (((h ^ 2)⁻¹ : ℝ) : ℂ))).summable
    have s3 := (hasSum_ite_eq (-zbasis i)
      ((((h ^ 2)⁻¹ : ℝ) : ℂ) * cexp (-(θ i : ℂ) * I))).summable
    rw [(s1.add s2).tsum_add s3, s1.tsum_add s2, tsum_ite_eq, tsum_ite_eq, tsum_ite_eq]
    simp only [axisSymbol, gcos]
    push_cast
    rw [Complex.cos, show -(θ i : ℂ) * I = -((θ i : ℂ) * I) by ring]
    ring

/-! ## Clause (1) -/

/-- An `ℓ²` sequence is bounded. -/
theorem bounded_of_memℓp_two {f : Zd d → ℝ} (hf : Memℓp f 2) : ∃ C, ∀ n, |f n| ≤ C := by
  obtain ⟨C, hC⟩ := memℓp_infty_iff.1 (hf.of_exponent_ge (p := ⊤) le_top)
  exact ⟨C, fun n => by simpa [Real.norm_eq_abs] using hC ⟨n, rfl⟩⟩



/-- **`prop:grid-jet`(1)**, the Laplacian identity: `u := κ_t * f` converges at every point and
`Δ_h u = t⁻²(u - f)`. -/
theorem grid_jet_1 (hd : 1 ≤ d) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (f : Zd d → ℝ)
    (hf : Memℓp f 2) :
    (∀ n, Summable fun m => discreteHelmholtz d h t m * f (n - m)) ∧
    ∀ n, gridLap h (kconv (discreteHelmholtz d h t) f) n =
      (t ^ 2)⁻¹ * (kconv (discreteHelmholtz d h t) f n - f n) := by
  obtain ⟨-, ⟨-, hκ, -⟩, -, hres, -⟩ := discrete_helmholtz_kernel hd hh ht
  obtain ⟨C, hC⟩ := bounded_of_memℓp_two hf
  refine ⟨fun n => summable_bounded_mul hκ hC n, fun n => ?_⟩
  set κ := discreteHelmholtz d h t
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hlap : ∀ k, gridLap h κ k = (t ^ 2)⁻¹ * κ k - (t ^ 2)⁻¹ * deltaZ k := by
    intro k
    have := hres k
    field_simp
    linarith
  rw [kconv_comm κ f, gridLap_kconv_right h hκ hC n]
  have h1 := summable_bounded_mul_right hκ hC n
  have h2 := summable_bounded_mul_right (summable_deltaZ (d := d)) hC n
  have hd0 : kconv f deltaZ n = f n := by rw [kconv_deltaZ_right]
  unfold kconv at hd0 ⊢
  simp_rw [hlap, mul_sub]
  rw [(h1.mul_left (t ^ 2)⁻¹ |>.congr fun m => by ring).tsum_sub
      (h2.mul_left (t ^ 2)⁻¹ |>.congr fun m => by ring)]
  rw [show (fun m => f m * ((t ^ 2)⁻¹ * κ (n - m))) = fun m => (t ^ 2)⁻¹ * (f m * κ (n - m))
      from funext fun m => by ring,
    show (fun m => f m * ((t ^ 2)⁻¹ * deltaZ (n - m))) =
      fun m => (t ^ 2)⁻¹ * (f m * deltaZ (n - m)) from funext fun m => by ring,
    tsum_mul_left, tsum_mul_left, hd0]

/-! ## Clause (3) -/

/-- At `ϑ = πeᵢ` the transform of a summable real kernel is real. -/
theorem gridFourier_pi_single (s : Zd d → ℝ) (i : Fin d) :
    gridFourier s (Pi.single i Real.pi) =
      ((∑' n, s n * (-1 : ℝ) ^ (n i) : ℝ) : ℂ) := by
  rw [gridFourier_eq, Complex.ofReal_tsum]
  congr 1
  funext n
  have hg : gphase (Pi.single i Real.pi) n = (n i : ℝ) * Real.pi := by
    unfold gphase
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  rw [hg]
  have he : cexp ((((n i : ℝ) * Real.pi : ℝ) : ℂ) * I) = (((-1 : ℝ) ^ (n i) : ℝ) : ℂ) := by
    push_cast
    rw [show ((n i : ℂ) * (Real.pi : ℂ) * I) = (n i : ℂ) * ((Real.pi : ℂ) * I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [he]
  push_cast
  ring

/-- **`prop:grid-jet`(3)**: there is no real kernel `s` on `ℤ^d` with `∑|s(n)| < ∞` such that
`s * s` is the kernel of `δᵢ²`. -/
theorem grid_jet_3 {h : ℝ} (hh : 0 < h) (i : Fin d) :
    ¬ ∃ s : Zd d → ℝ, Summable (fun n => |s n|) ∧ kconv s s = secondDiffKernel h i := by
  rintro ⟨s, hs, hss⟩
  have hsum : Summable s := hs.of_abs
  have h1 := gridFourier_kconv hsum hsum (Pi.single i Real.pi)
  rw [hss, (grid_jet_notation (d := d) h).2.2 i, gridFourier_pi_single] at h1
  have hax : axisSymbol h i (Pi.single i Real.pi) = 4 * (h ^ 2)⁻¹ := by
    simp only [axisSymbol, gcos, Pi.single_eq_same, Real.cos_pi]
    ring
  rw [hax] at h1
  set r : ℝ := ∑' n, s n * (-1 : ℝ) ^ (n i)
  have h2 : (-(4 * (h ^ 2)⁻¹) : ℝ) = r * r := by exact_mod_cast h1
  have h3 : 0 < (h ^ 2)⁻¹ := by positivity
  nlinarith [mul_self_nonneg r]

/-! ## Clause (4), the kernel -/

/-- `e^{iπr} = (-1)^r` for an integer `r`. -/
theorem cexp_int_mul_pi_I (r : ℤ) : cexp ((r : ℂ) * (Real.pi * I)) = (-1 : ℂ) ^ r := by
  rw [Complex.exp_int_mul, Complex.exp_pi_mul_I]

theorem neg_one_zpow_neg' (r : ℤ) : (-1 : ℂ) ^ (-r) = (-1 : ℂ) ^ r := by
  rw [← inv_zpow', inv_neg, inv_one]

/-- An integer is not `1/2`. -/
theorem intCast_ne_half (m : ℤ) : (m : ℝ) ≠ 1 / 2 := by
  intro h
  have : ((2 * m : ℤ) : ℝ) = 1 := by push_cast; rw [h]; norm_num
  have : 2 * m = 1 := by exact_mod_cast this
  omega

/-- `∫_{-π}^{π} e^{-ikx} dx = 2π δ_{k0}`. -/
theorem integral_cexp_int (k : ℤ) :
    ∫ x in Icc (-Real.pi) Real.pi, cexp (-((((k : ℝ) * x : ℝ)) : ℂ) * I) =
      if k = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
      intervalIntegral.integral_const]
    rw [Complex.real_smul, mul_one]
    push_cast
    ring
  · have hc : (-(k : ℂ) * I) ≠ 0 := by simp [hk]
    have hx : ∀ x : ℝ, cexp (-((((k : ℝ) * x : ℝ)) : ℂ) * I) = cexp ((-(k : ℂ) * I) * x) := by
      intro x
      congr 1
      push_cast
      ring
    simp_rw [hx]
    rw [integral_exp_mul_complex hc]
    have h1 : cexp (-(k : ℂ) * I * (Real.pi : ℂ)) = (-1 : ℂ) ^ (-k) := by
      rw [← cexp_int_mul_pi_I]
      congr 1
      push_cast
      ring
    have h2 : cexp (-(k : ℂ) * I * ((-Real.pi : ℝ) : ℂ)) = (-1 : ℂ) ^ k := by
      rw [← cexp_int_mul_pi_I]
      congr 1
      push_cast
      ring
    rw [h1, h2, neg_one_zpow_neg', sub_self, zero_div]

/-- The coefficient `(-1)^{m+1}(2/πh) m/(m² - 1/4)` of the half-sample kernel. -/
noncomputable def halfSampleCoeff (h : ℝ) (m : ℤ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) * (2 / (Real.pi * h)) * ((m : ℝ) / ((m : ℝ) ^ 2 - 1 / 4))

/-- `∫_{-π}^{π} S(x) e^{-imx} dx = 2π s_m`, with `S(x) = 2ih⁻¹sin(x/2)` on `(-π, π]`. -/
theorem integral_halfSample {h : ℝ} (hh : 0 < h) (m : ℤ) :
    ∫ x in Icc (-Real.pi) Real.pi,
      2 * I * ((h⁻¹ * Real.sin (toIocMod Real.two_pi_pos (-Real.pi) x / 2) : ℝ) : ℂ) *
        cexp (-((((m : ℝ) * x : ℝ)) : ℂ) * I) =
      ((2 * Real.pi * halfSampleCoeff h m : ℝ) : ℂ) := by
  rw [integral_Icc_eq_integral_Ioc]
  set c₁ : ℂ := I * (1 / 2 - m) with hc₁
  set c₂ : ℂ := -I * (1 / 2 + m) with hc₂
  have hm1 : (1 / 2 - (m : ℂ)) ≠ 0 := by
    intro h0
    apply intCast_ne_half m
    have : ((1 / 2 - m : ℝ) : ℂ) = 0 := by push_cast; exact h0
    have := Complex.ofReal_eq_zero.1 this
    linarith
  have hm2 : (1 / 2 + (m : ℂ)) ≠ 0 := by
    intro h0
    apply intCast_ne_half (-m)
    have : ((1 / 2 + m : ℝ) : ℂ) = 0 := by push_cast; exact h0
    have := Complex.ofReal_eq_zero.1 this
    push_cast
    linarith
  have hc₁0 : c₁ ≠ 0 := mul_ne_zero I_ne_zero hm1
  have hc₂0 : c₂ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hm2
  have hpt : ∀ x ∈ Ioc (-Real.pi) Real.pi,
      2 * I * ((h⁻¹ * Real.sin (toIocMod Real.two_pi_pos (-Real.pi) x / 2) : ℝ) : ℂ) *
        cexp (-((((m : ℝ) * x : ℝ)) : ℂ) * I) =
      ((h⁻¹ : ℝ) : ℂ) * (cexp (c₁ * x) - cexp (c₂ * x)) := by
    intro x hx
    rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨hx.1, by linarith [hx.2]⟩]
    have e1 : cexp (c₁ * x) = cexp ((x : ℂ) / 2 * I) * cexp (-((m : ℂ) * x) * I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hc₁]
      ring
    have e2 : cexp (c₂ * x) = cexp (-((x : ℂ) / 2) * I) * cexp (-((m : ℂ) * x) * I) := by
      rw [← Complex.exp_add]
      congr 1
      rw [hc₂]
      ring
    rw [e1, e2]
    push_cast
    rw [Complex.sin]
    linear_combination ((h : ℂ)⁻¹ * (cexp (-((x : ℂ) / 2) * I) - cexp ((x : ℂ) / 2 * I)) *
      cexp (-((m : ℂ) * x) * I)) * Complex.I_sq
  rw [setIntegral_congr_fun measurableSet_Ioc hpt,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ => cexp (c₁ * x)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun x : ℝ => cexp (c₂ * x)).intervalIntegrable _ _),
    integral_exp_mul_complex hc₁0, integral_exp_mul_complex hc₂0]
  set σ : ℂ := (-1 : ℂ) ^ m with hσ
  have hp : cexp ((Real.pi : ℂ) / 2 * I) = I := Complex.exp_pi_div_two_mul_I
  have hn : cexp (-(Real.pi : ℂ) / 2 * I) = -I := Complex.exp_neg_pi_div_two_mul_I
  have hmp : cexp ((m : ℂ) * (Real.pi * I)) = σ := cexp_int_mul_pi_I m
  have hmn : cexp (((-m : ℤ) : ℂ) * (Real.pi * I)) = σ := by
    rw [cexp_int_mul_pi_I, neg_one_zpow_neg']
  have a1 : cexp (c₁ * (Real.pi : ℂ)) = I * σ := by
    rw [← hp, ← hmn, ← Complex.exp_add]
    congr 1
    rw [hc₁]
    push_cast
    ring
  have a2 : cexp (c₁ * ((-Real.pi : ℝ) : ℂ)) = -I * σ := by
    rw [← hn, ← hmp, ← Complex.exp_add]
    congr 1
    rw [hc₁]
    push_cast
    ring
  have a3 : cexp (c₂ * (Real.pi : ℂ)) = -I * σ := by
    rw [← hn, ← hmn, ← Complex.exp_add]
    congr 1
    rw [hc₂]
    push_cast
    ring
  have a4 : cexp (c₂ * ((-Real.pi : ℝ) : ℂ)) = I * σ := by
    rw [← hp, ← hmp, ← Complex.exp_add]
    congr 1
    rw [hc₂]
    push_cast
    ring
  rw [a1, a2, a3, a4]
  have hsig : ((-1 : ℝ) ^ (m + 1) : ℝ) = -((-1 : ℝ) ^ m) := by
    rw [zpow_add_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    ring
  have hq : ((m : ℂ) ^ 2 - 1 / 4) = -((1 / 2 - (m : ℂ)) * (1 / 2 + (m : ℂ))) := by ring
  have hq0 : ((m : ℂ) ^ 2 - 1 / 4) ≠ 0 := by
    rw [hq]
    exact neg_ne_zero.2 (mul_ne_zero hm1 hm2)
  unfold halfSampleCoeff
  rw [hsig]
  push_cast
  rw [← hσ]
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hh0 : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hh.ne'
  have h1' : (1 - 2 * (m : ℂ)) ≠ 0 := fun h0 => hm1 (by linear_combination h0 / 2)
  have h2' : (1 + 2 * (m : ℂ)) ≠ 0 := fun h0 => hm2 (by linear_combination h0 / 2)
  have h3' : ((m : ℂ) ^ 2 * 4 - 1) ≠ 0 := fun h0 => hq0 (by linear_combination h0 / 4)
  rw [hc₁, hc₂]
  field_simp
  ring

/-- The integrand of `halfSampleKernel` factors over the coordinates. -/
theorem halfSample_integrand_prod (h : ℝ) (i : Fin d) (n : Zd d) (θ : Fin d → ℝ) :
    halfSampleSymbol h i θ * cexp (-((((∑ j, (n j : ℝ) * θ j : ℝ)) : ℂ) * I)) =
      ∏ j, ((if j = i then
          2 * I * ((h⁻¹ * Real.sin (toIocMod Real.two_pi_pos (-Real.pi) (θ j) / 2) : ℝ) : ℂ)
          else 1) * cexp (-((((n j : ℝ) * θ j : ℝ)) : ℂ) * I)) := by
  rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
    ← Complex.exp_sum]
  unfold halfSampleSymbol
  congr 2
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  simp only [neg_mul]

/-- **The kernel of `S_i`**: `s(n) = s_{n_i}` on the `i`-th axis and `0` off it. -/
theorem halfSampleKernel_eq (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (i : Fin d) (n : Zd d) :
    halfSampleKernel h i n =
      if (∀ j, j ≠ i → n j = 0) then ((halfSampleCoeff h (n i) : ℝ) : ℂ) else 0 := by
  unfold halfSampleKernel gridCoeff
  simp_rw [halfSample_integrand_prod]
  rw [phaseCube, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod
    (fun j (x : ℝ) => (if j = i then
      2 * I * ((h⁻¹ * Real.sin (toIocMod Real.two_pi_pos (-Real.pi) x / 2) : ℝ) : ℂ)
      else 1) * cexp (-((((n j : ℝ) * x : ℝ)) : ℂ) * I)),
    Fintype.prod_eq_mul_prod_compl i]
  simp only [↓reduceIte]
  rw [integral_halfSample hh]
  have hrest : ∀ j ∈ ({i}ᶜ : Finset (Fin d)),
      (∫ x in Icc (-Real.pi) Real.pi, (if j = i then
          2 * I * ((h⁻¹ * Real.sin (toIocMod Real.two_pi_pos (-Real.pi) x / 2) : ℝ) : ℂ)
          else 1) * cexp (-((((n j : ℝ) * x : ℝ)) : ℂ) * I)) =
        if n j = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
    intro j hj
    have hji : j ≠ i := by simpa using hj
    simp only [if_neg hji, one_mul]
    exact integral_cexp_int (n j)
  rw [Finset.prod_congr rfl hrest]
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  split_ifs with hc
  · rw [Finset.prod_congr rfl fun j hj => if_pos (hc j (by simpa using hj)), Finset.prod_const,
      Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
    have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  · push Not at hc
    obtain ⟨j, hji, hj⟩ := hc
    rw [Finset.prod_eq_zero (i := j) (by simpa using hji) (if_neg hj), mul_zero, mul_zero]

theorem zsmul_zbasis_apply (m : ℤ) (i j : Fin d) :
    (m • zbasis i) j = if j = i then m else 0 := by
  by_cases hj : j = i
  · subst hj; simp [zbasis]
  · simp [zbasis, hj]

/-- **`prop:grid-jet`(4)**, the kernel: real, carried by the `i`-th axis, odd along it, with
`s(meᵢ) = (-1)^{m+1}(2/πh) m/(m² - 1/4)`, `s(0) = 0`, and not summable. -/
theorem grid_jet_4_kernel (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) (i : Fin d) :
    (∀ n, (halfSampleKernel h i n).im = 0) ∧
    IsAxisCarried i (halfSampleKernel h i) ∧
    (∀ m : ℤ, halfSampleKernel h i ((-m) • zbasis i) = -halfSampleKernel h i (m • zbasis i)) ∧
    (∀ m : ℤ, halfSampleKernel h i (m • zbasis i) =
      (((-1 : ℝ) ^ (m + 1) * (2 / (Real.pi * h)) * ((m : ℝ) / ((m : ℝ) ^ 2 - 1 / 4)) : ℝ) : ℂ)) ∧
    halfSampleKernel h i 0 = 0 ∧
    ¬ Summable (fun n => ‖halfSampleKernel h i n‖) := by
  have hK := halfSampleKernel_eq hd hh i
  have hax : ∀ m : ℤ, halfSampleKernel h i (m • zbasis i) = ((halfSampleCoeff h m : ℝ) : ℂ) := by
    intro m
    rw [hK, if_pos fun j hj => by rw [zsmul_zbasis_apply, if_neg hj], zsmul_zbasis_apply,
      if_pos rfl]
  have hne : (-1 : ℝ) ≠ 0 := by norm_num
  refine ⟨fun n => ?_, fun n hn => ?_, fun m => ?_, hax, ?_, ?_⟩
  · rw [hK]
    split_ifs <;> simp
  · rw [hK] at hn
    split_ifs at hn with hc
    · refine ⟨n i, funext fun j => ?_⟩
      rw [zsmul_zbasis_apply]
      split_ifs with hj
      · rw [hj]
      · exact hc j hj
    · exact absurd rfl hn
  · rw [hax, hax]
    have hs : (-1 : ℝ) ^ (-m + 1) = (-1 : ℝ) ^ (m + 1) := by
      rw [zpow_add_one₀ hne, zpow_add_one₀ hne, ← inv_zpow', inv_neg, inv_one]
    simp only [halfSampleCoeff, Int.cast_neg, hs, neg_sq, neg_div]
    push_cast
    ring
  · have := hax 0
    rw [zero_smul] at this
    rw [this]
    simp [halfSampleCoeff]
  · intro hs
    set c : ℝ := 2 / (Real.pi * h) with hc
    have hc0 : 0 < c := by positivity
    have hinj : Function.Injective fun k : ℕ => ((k : ℤ) + 1) • zbasis (d := d) i := by
      intro a b hab
      have := congrFun hab i
      simp only [zsmul_zbasis_apply, ↓reduceIte] at this
      omega
    have h1 := hs.comp_injective hinj
    have h2 : Summable fun k : ℕ => c * (1 / ((k + 1 : ℕ) : ℝ)) := by
      refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h1
      simp only [Function.comp_apply]
      rw [show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, hax, Complex.norm_real,
        Real.norm_eq_abs, halfSampleCoeff, abs_mul, abs_mul, abs_neg_one_zpow, one_mul,
        ← hc, abs_of_pos hc0]
      refine mul_le_mul_of_nonneg_left ?_ hc0.le
      set y : ℝ := ((k + 1 : ℕ) : ℝ) with hy
      have hy1 : 1 ≤ y := by rw [hy]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      push_cast at hy ⊢
      rw [← hy]
      have hq : 0 < y ^ 2 - 1 / 4 := by nlinarith
      rw [abs_of_pos (div_pos (by linarith) hq), div_le_div_iff₀ (by linarith) hq]
      nlinarith
    have h3 : Summable fun k : ℕ => 1 / ((k + 1 : ℕ) : ℝ) := by
      have := h2.mul_left c⁻¹
      refine this.congr fun k => ?_
      field_simp
    exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).1 h3)

end Pyramids
