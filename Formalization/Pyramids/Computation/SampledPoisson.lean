/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Computation
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable

/-!
# The sampled level: summable samples and the Poisson form

Blueprint: `blueprint/src/parts/07-computation.tex`, `def:computed-pyramid-levels` (the claim in its
annotation) and `prop:transfer-uniformly-close`, which reads it first. Phase 5, wave 3b.

**The route: Poisson summation for Gaussians only.** Each factor of the continuum transform is a
Laplace transform, `(1 + b|ω|²)⁻¹ = ∫₀^∞ e^{-u} e^{-ub|ω|²} du`, so the transform of level `n` is
`∫ e^{-S(u)|ω|²} dμ(u)`, with `μ` the product of `n` exponential laws (`mixLaw`) and
`S(u) = ∑ᵢ t²q^{2i}uᵢ` (`mixScale`); the product of the integrals is the integral of the product
(`integral_mixLaw_exp`). For `n ≥ 2`, `1/S` is `μ`-integrable: by the arithmetic-geometric mean
inequality `1/S ≤ ∏ᵢ uᵢ^{-1/n}/(nt²)`, and `∫ u^{-1/n}e^{-u} du = Γ(1 - 1/n)` is finite
(`integrable_inv_mixScale`). Fubini then writes the kernel as a mixture of Gaussians,
`K_n(x) = ∫ (4πS)⁻¹ e^{-|x|²/(4S)} dμ` (`continuumLevelKernel_eq_mixture`), so the samples are
nonnegative. For a single Gaussian the Poisson formula is Jacobi's
(`Complex.tsum_exp_neg_quadratic`, on `ℤ`, squared on `ℤ²`: `tsum_gauss_phase_two`). Integrating
it against `μ` (both exchanges are `integral_tsum_of_summable_integral_norm`) gives
`∑ₖ K_n(Lk)e^{i⟨k,Θ⟩} = L⁻² ∑ⱼ 𝒞_n(Θ + 2πj)`, `L = qⁿh`, for every `Θ`; the samples are summable
because their partial sums are bounded by the integral of the Gaussian sums at `Θ = 0`.

The periodization converges because `𝒞_n(Θ) ≤ q²ρ_q⁴/|Θ|⁴` for `n ≥ 2`
(`continuumTransfer_le_quartic`) and `|Θ + 2πk| ≥ π‖k‖` on `Π` (`normSq_add_two_pi_ge`); a general
`Θ` is moved into `Π` by an integer translation.

No Fejér summation and no positivity of a Fourier coefficient of a continuous function is used: the
blueprint's earlier route needed both.
-/

namespace Pyramids

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal Topology

/-! ## Gaussian sums -/

/-- `n ↦ e^{-cn²}` is summable on `ℤ`, `c > 0`. -/
theorem summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  have hτ : 0 < (I * ((c / Real.pi : ℝ) : ℂ)).im := by
    simp only [mul_im, I_re, ofReal_re, I_im, ofReal_im, mul_zero, one_mul, zero_add]
    exact div_pos hc Real.pi_pos
  have hs := ((summable_jacobiTheta₂_term_iff 0 _).2 hτ).norm
  refine hs.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  simp only [mul_im, I_re, ofReal_re, I_im, ofReal_im, mul_zero, one_mul, zero_add, zero_im]
  congr 1
  field_simp
  simp

/-- A shifted Gaussian is summable on `ℤ`: `(x + n)² ≥ n²/2 - x²`. -/
theorem summable_exp_neg_mul_int_add_sq {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable fun n : ℤ => Real.exp (-c * (x + n) ^ 2) := by
  refine ((summable_exp_neg_mul_int_sq (half_pos hc)).mul_left
    (Real.exp (c * x ^ 2))).of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_nonneg hc.le (sq_nonneg (x + (n : ℝ) / 2))]

/-- **Jacobi's formula with a phase**, on `ℤ`: for `α > 0` and real `φ`,
`∑ₙ e^{-αn²}e^{inφ} = √(π/α) ∑ₙ e^{-(φ + 2πn)²/(4α)}`. -/
theorem tsum_gauss_phase {α : ℝ} (hα : 0 < α) (φ : ℝ) :
    ∑' n : ℤ, (Real.exp (-α * (n : ℝ) ^ 2) : ℂ) * cexp (((n : ℝ) * φ : ℝ) * I) =
      (Real.sqrt (Real.pi / α) : ℂ) *
        ∑' n : ℤ, (Real.exp (-(φ + 2 * Real.pi * n) ^ 2 / (4 * α)) : ℂ) := by
  have hπ := Real.pi_pos
  set a : ℝ := α / Real.pi with ha
  have ha0 : 0 < a := div_pos hα hπ
  have key := Complex.tsum_exp_neg_quadratic (a := (a : ℂ)) (by simpa using ha0)
    ((φ / (2 * Real.pi) : ℝ) * I)
  have hl : ∀ n : ℤ, cexp (-Real.pi * (a : ℂ) * (n : ℂ) ^ 2 +
      2 * Real.pi * (((φ / (2 * Real.pi) : ℝ) : ℂ) * I) * n) =
      (Real.exp (-α * (n : ℝ) ^ 2) : ℂ) * cexp (((n : ℝ) * φ : ℝ) * I) := by
    intro n
    rw [ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [ha]
    push_cast
    field_simp
  have hr : ∀ n : ℤ, cexp (-Real.pi / (a : ℂ) * ((n : ℂ) + I * (((φ / (2 * Real.pi) : ℝ) : ℂ) * I))
      ^ 2) = (Real.exp (-(φ + 2 * Real.pi * ((-n : ℤ) : ℝ)) ^ 2 / (4 * α)) : ℂ) := by
    intro n
    rw [ofReal_exp]
    congr 1
    simp only [ha]
    push_cast
    field_simp
    ring_nf
    have h4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num
    simp only [h4, I_sq]
    ring
  simp_rw [hl, hr] at key
  rw [key]
  have hneg : ∑' n : ℤ, (Real.exp (-(φ + 2 * Real.pi * ((-n : ℤ) : ℝ)) ^ 2 / (4 * α)) : ℂ) =
      ∑' n : ℤ, (Real.exp (-(φ + 2 * Real.pi * (n : ℝ)) ^ 2 / (4 * α)) : ℂ) :=
    (Equiv.neg ℤ).tsum_eq (fun n : ℤ => (Real.exp (-(φ + 2 * Real.pi * (n : ℝ)) ^ 2 / (4 * α)) : ℂ))
  rw [hneg]
  have e1 : (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow ha0.le]
    push_cast
    rfl
  rw [e1, ← ofReal_one, ← ofReal_div, one_div, ← Real.sqrt_inv, ha, inv_div]

/-! ## Sums over `ℤ²` of products -/

/-- A sum over `ℤ²` of a product of two norm-summable factors is the product of the sums. -/
theorem tsum_zd2_mul {f g : ℤ → ℂ} (hf : Summable fun n => ‖f n‖) (hg : Summable fun n => ‖g n‖) :
    ∑' k : Zd 2, f (k 0) * g (k 1) = (∑' n, f n) * ∑' n, g n := by
  rw [tsum_mul_tsum_of_summable_norm hf hg, ← (finTwoArrowEquiv ℤ).symm.tsum_eq]
  simp [finTwoArrowEquiv_symm_apply]

/-- A product of two nonnegative summable factors is summable over `ℤ²`. -/
theorem summable_zd2_mul {f g : ℤ → ℝ} (hf : Summable f) (hg : Summable g) (hf0 : 0 ≤ f)
    (hg0 : 0 ≤ g) : Summable fun k : Zd 2 => f (k 0) * g (k 1) := by
  have h := hf.mul_of_nonneg hg hf0 hg0
  rw [← (finTwoArrowEquiv ℤ).symm.summable_iff]
  simpa [Function.comp_def, finTwoArrowEquiv_symm_apply] using h

/-- **Jacobi's formula with a phase on `ℤ²`.** For `s, L > 0` and `Θ ∈ ℝ²`, the Gaussian
`e^{-|Lk|²/(4s)}` is summable on `ℤ²` and
`∑ₖ e^{-|Lk|²/(4s)}e^{i⟨k,Θ⟩} = (4πs/L²) ∑ⱼ e^{-s|Θ + 2πj|²/L²}`. -/
theorem tsum_gauss_phase_two {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (Θ : Fin 2 → ℝ) :
    Summable (fun k : Zd 2 => Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * s))) ∧
      Summable (fun j : Zd 2 => Real.exp (-(s *
          (((Θ 0 + 2 * Real.pi * j 0) ^ 2 + (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2)))) ∧
      ∑' k : Zd 2, (Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * s)) : ℂ) *
          cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I) =
        ((4 * Real.pi * s / L ^ 2 : ℝ) : ℂ) * ∑' j : Zd 2, (Real.exp (-(s *
          (((Θ 0 + 2 * Real.pi * j 0) ^ 2 + (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2))) : ℂ) := by
  have hπ := Real.pi_pos
  set α : ℝ := L ^ 2 / (4 * s) with hαdef
  have hα : 0 < α := by positivity
  have hsum1 : Summable fun n : ℤ => Real.exp (-α * (n : ℝ) ^ 2) := summable_exp_neg_mul_int_sq hα
  -- the factors
  have hsplit : ∀ k : Zd 2, Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * s)) =
      Real.exp (-α * (k 0 : ℝ) ^ 2) * Real.exp (-α * (k 1 : ℝ) ^ 2) := by
    intro k
    rw [← Real.exp_add, hαdef]
    congr 1
    field_simp
    ring
  have hrsplit : ∀ j : Zd 2, Real.exp (-(s *
      (((Θ 0 + 2 * Real.pi * j 0) ^ 2 + (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2))) =
      Real.exp (-(Θ 0 + 2 * Real.pi * j 0) ^ 2 / (4 * α)) *
        Real.exp (-(Θ 1 + 2 * Real.pi * j 1) ^ 2 / (4 * α)) := by
    intro j
    rw [← Real.exp_add, hαdef]
    congr 1
    field_simp
    ring
  have hreal : ∀ φ : ℝ, Summable fun n : ℤ => Real.exp (-(φ + 2 * Real.pi * n) ^ 2 / (4 * α)) := by
    intro φ
    have h := summable_exp_neg_mul_int_add_sq (c := Real.pi ^ 2 / α) (by positivity)
      (φ / (2 * Real.pi))
    refine h.congr fun n => ?_
    congr 1
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hsplit]
    exact summable_zd2_mul hsum1 hsum1 (fun _ => (Real.exp_pos _).le) fun _ => (Real.exp_pos _).le
  · refine (summable_zd2_mul (hreal (Θ 0)) (hreal (Θ 1)) (fun _ => (Real.exp_pos _).le)
      fun _ => (Real.exp_pos _).le).congr fun j => ?_
    rw [hrsplit]
  -- the left side
  have hnorm1 : ∀ φ : ℝ, Summable fun n : ℤ =>
      ‖(Real.exp (-α * (n : ℝ) ^ 2) : ℂ) * cexp (((n : ℝ) * φ : ℝ) * I)‖ := by
    intro φ
    refine hsum1.congr fun n => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm2 : ∀ φ : ℝ, Summable fun n : ℤ =>
      ‖(Real.exp (-(φ + 2 * Real.pi * n) ^ 2 / (4 * α)) : ℂ)‖ := by
    intro φ
    refine (hreal φ).congr fun n => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hl : ∀ k : Zd 2, (Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * s)) : ℂ) *
      cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I) =
      ((Real.exp (-α * (k 0 : ℝ) ^ 2) : ℂ) * cexp ((((k 0 : ℤ) : ℝ) * Θ 0 : ℝ) * I)) *
        ((Real.exp (-α * (k 1 : ℝ) ^ 2) : ℂ) * cexp ((((k 1 : ℤ) : ℝ) * Θ 1 : ℝ) * I)) := by
    intro k
    rw [hsplit, Fin.sum_univ_two]
    push_cast
    rw [add_mul, Complex.exp_add]
    ring
  have hr : ∀ j : Zd 2, (Real.exp (-(s *
      (((Θ 0 + 2 * Real.pi * j 0) ^ 2 + (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2))) : ℂ) =
      (Real.exp (-(Θ 0 + 2 * Real.pi * (j 0 : ℤ)) ^ 2 / (4 * α)) : ℂ) *
        (Real.exp (-(Θ 1 + 2 * Real.pi * (j 1 : ℤ)) ^ 2 / (4 * α)) : ℂ) := by
    intro j
    rw [hrsplit]
    push_cast
    rfl
  simp_rw [hl, hr]
  rw [tsum_zd2_mul (hnorm1 (Θ 0)) (hnorm1 (Θ 1)), tsum_zd2_mul (hnorm2 (Θ 0)) (hnorm2 (Θ 1)),
    tsum_gauss_phase hα, tsum_gauss_phase hα]
  have hsq : Real.sqrt (Real.pi / α) * Real.sqrt (Real.pi / α) = 4 * Real.pi * s / L ^ 2 := by
    rw [Real.mul_self_sqrt (by positivity), hαdef]
    field_simp
  rw [← hsq]
  push_cast
  ring

/-! ## The exponential law and the mixture of `n` of them -/

/-- **The exponential law** `e^{-u} du` on `(0, ∞)`. -/
noncomputable def expLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun u => ((Real.exp (-u)).toNNReal : ℝ≥0∞)

theorem measurable_expDensity : Measurable fun u : ℝ => (Real.exp (-u)).toNNReal :=
  Measurable.real_toNNReal (by fun_prop)

theorem integral_expLaw (g : ℝ → ℝ) :
    ∫ u, g u ∂expLaw = ∫ u in Ioi 0, Real.exp (-u) * g u := by
  rw [expLaw, integral_withDensity_eq_integral_smul measurable_expDensity]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]

theorem integrable_expLaw_iff {g : ℝ → ℝ} :
    Integrable g expLaw ↔ IntegrableOn (fun u => Real.exp (-u) * g u) (Ioi 0) := by
  rw [expLaw, integrable_withDensity_iff_integrable_smul measurable_expDensity, IntegrableOn]
  refine integrable_congr (Eventually.of_forall fun u => ?_)
  simp [NNReal.smul_def, Real.coe_toNNReal _ (Real.exp_pos _).le]

instance : IsProbabilityMeasure expLaw := by
  constructor
  have hi : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi 0) := by
    simpa using exp_neg_integrableOn_Ioi 0 one_pos
  rw [expLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have e : ∫⁻ u in Ioi 0, ((Real.exp (-u)).toNNReal : ℝ≥0∞) =
      ENNReal.ofReal (∫ u in Ioi 0, Real.exp (-u)) :=
    (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun u => (Real.exp_pos _).le)).symm
  rw [e, integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

/-- `∫ e^{-ub} dexpLaw(u) = (1 + b)⁻¹` for `b ≥ 0`. -/
theorem integral_expLaw_exp {b : ℝ} (hb : 0 ≤ b) :
    ∫ u, Real.exp (-(u * b)) ∂expLaw = (1 + b)⁻¹ := by
  rw [integral_expLaw]
  have e : ∀ u : ℝ, Real.exp (-u) * Real.exp (-(u * b)) = Real.exp (-(1 + b) * u) := by
    intro u; rw [← Real.exp_add]; ring_nf
  simp_rw [e]
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

theorem ae_expLaw_pos : ∀ᵐ u ∂expLaw, 0 < u :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

/-- **The mixing law**: `n` independent exponential laws. -/
noncomputable def mixLaw (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi fun _ => expLaw

instance (n : ℕ) : IsProbabilityMeasure (mixLaw n) := by
  unfold mixLaw; infer_instance

/-- **The scale** `S(u) := ∑ᵢ bᵢuᵢ` of the Gaussian mixed at `u`. -/
def mixScale {n : ℕ} (b : Fin n → ℝ) (u : Fin n → ℝ) : ℝ := ∑ i, b i * u i

theorem ae_mixLaw_pos (n : ℕ) : ∀ᵐ u ∂mixLaw n, ∀ i, 0 < u i :=
  ae_all_iff.2 fun i => (Measure.tendsto_eval_ae_ae (i := i)).eventually ae_expLaw_pos

theorem continuous_mixScale {n : ℕ} (b : Fin n → ℝ) : Continuous (mixScale b) := by
  unfold mixScale; fun_prop

/-- **The mixture**: `∫ e^{-S(u)X} dμ(u) = ∏ᵢ (1 + bᵢX)⁻¹` for `bᵢ, X ≥ 0`. -/
theorem integral_mixLaw_exp {n : ℕ} {b : Fin n → ℝ} (hb : ∀ i, 0 ≤ b i) {X : ℝ} (hX : 0 ≤ X) :
    ∫ u, Real.exp (-(mixScale b u * X)) ∂mixLaw n = ∏ i, (1 + b i * X)⁻¹ := by
  have e : ∀ u : Fin n → ℝ, Real.exp (-(mixScale b u * X)) =
      ∏ i, Real.exp (-(u i * (b i * X))) := by
    intro u
    rw [← Real.exp_sum, mixScale, Finset.sum_mul, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [e]
  rw [mixLaw, integral_fintype_prod_eq_prod (f := fun i u => Real.exp (-(u * (b i * X))))]
  exact Finset.prod_congr rfl fun i _ => integral_expLaw_exp (mul_nonneg (hb i) hX)

/-- **`1/S` is integrable for `n ≥ 2`**, when every `bᵢ ≥ c > 0`: by the arithmetic-geometric mean
inequality `1/S ≤ (cn)⁻¹∏ᵢ uᵢ^{-1/n}`, and `∫ u^{-1/n}e^{-u} du` converges. -/
theorem integrable_inv_mixScale {n : ℕ} (hn : 2 ≤ n) {b : Fin n → ℝ} {c : ℝ} (hc : 0 < c)
    (hb : ∀ i, c ≤ b i) : Integrable (fun u => (mixScale b u)⁻¹) (mixLaw n) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  set p : ℝ := (n : ℝ)⁻¹ with hp
  have hp0 : 0 < p := inv_pos.2 hn0
  have hφ : Integrable (fun u : ℝ => u ^ (-p)) expLaw := by
    rw [integrable_expLaw_iff]
    have h := Real.GammaIntegral_convergent (s := 1 - p) (by
      rw [hp]; have : (n : ℝ)⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ hn0 (by norm_num)]; linarith
      linarith)
    refine h.congr_fun (fun u _ => ?_) measurableSet_Ioi
    simp only
    congr 1
    ring_nf
  have hprod : Integrable (fun u : Fin n → ℝ => ∏ i, u i ^ (-p)) (mixLaw n) :=
    Integrable.fintype_prod (f := fun _ u => u ^ (-p)) fun _ => hφ
  refine (hprod.const_mul (c * n)⁻¹).mono' ?_ ?_
  · exact (Measurable.inv (continuous_mixScale b).measurable).aestronglyMeasurable
  filter_upwards [ae_mixLaw_pos n] with u hu
  have hw : ∑ i : Fin n, p = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hp,
      mul_inv_cancel₀ hn0.ne']
  have amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => p) u
    (fun _ _ => hp0.le) hw (fun i _ => (hu i).le)
  have hG : 0 < ∏ i, u i ^ p := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (hu i) _
  have hS : c * n * ∏ i, u i ^ p ≤ mixScale b u := by
    have h1 : c * n * ∏ i, u i ^ p ≤ c * n * ∑ i, p * u i :=
      mul_le_mul_of_nonneg_left amgm (by positivity)
    have h2 : c * n * ∑ i, p * u i = ∑ i, c * u i := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, hp]
      field_simp
    have h3 : ∑ i, c * u i ≤ mixScale b u :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hu i).le
    linarith
  have hSpos : 0 < mixScale b u := lt_of_lt_of_le (by positivity) hS
  rw [Real.norm_of_nonneg (inv_nonneg.2 hSpos.le)]
  calc (mixScale b u)⁻¹ ≤ (c * n * ∏ i, u i ^ p)⁻¹ := inv_anti₀ (by positivity) hS
    _ = (c * n)⁻¹ * ∏ i, u i ^ (-p) := by
      rw [mul_inv, ← Finset.prod_inv_distrib]
      congr 1
      exact Finset.prod_congr rfl fun i _ => (Real.rpow_neg (hu i).le p).symm

/-! ## The kernel as a mixture of Gaussians -/

/-- The Gaussian `e^{-s|ω|²}` in the plane, with its integral against `cos⟨ω, x⟩`:
`∫ e^{-s|ω|²} cos⟨ω, x⟩ dω = (π/s) e^{-|x|²/(4s)}`. -/
theorem gauss_cos_two {s : ℝ} (hs : 0 < s) (x : Fin 2 → ℝ) :
    Integrable (fun ω : Fin 2 → ℝ => Real.exp (-(s * (ω 0 ^ 2 + ω 1 ^ 2)))) ∧
      ∫ ω : Fin 2 → ℝ, Real.exp (-(s * (ω 0 ^ 2 + ω 1 ^ 2))) * Real.cos (ω 0 * x 0 + ω 1 * x 1) =
        Real.pi / s * Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (4 * s)) := by
  have hb : 0 < (s : ℂ).re := by simpa using hs
  set c : Fin 2 → ℂ := fun i => (x i : ℂ) * I with hc
  have hint := GaussianFourier.integrable_cexp_neg_mul_sum_add hb c
  have hI := GaussianFourier.integral_cexp_neg_mul_sum_add hb c
  have hz : ∀ ω : Fin 2 → ℝ, -(s : ℂ) * ∑ i, (ω i : ℂ) ^ 2 + ∑ i, c i * ω i =
      ((-(s * (ω 0 ^ 2 + ω 1 ^ 2)) : ℝ) : ℂ) + ((ω 0 * x 0 + ω 1 * x 1 : ℝ) : ℂ) * I := by
    intro ω
    simp only [hc, Fin.sum_univ_two]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · refine hint.norm.congr (Eventually.of_forall fun ω => ?_)
    simp only
    rw [hz, Complex.norm_exp, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
    simp
  have hre : ∀ ω : Fin 2 → ℝ,
      Real.exp (-(s * (ω 0 ^ 2 + ω 1 ^ 2))) * Real.cos (ω 0 * x 0 + ω 1 * x 1) =
        RCLike.re (cexp (-(s : ℂ) * ∑ i, (ω i : ℂ) ^ 2 + ∑ i, c i * ω i)) := by
    intro ω
    rw [hz, RCLike.re_to_complex, Complex.exp_add, ← ofReal_exp, re_ofReal_mul,
      exp_ofReal_mul_I_re]
  simp_rw [hre]
  rw [integral_re hint, hI, RCLike.re_to_complex]
  have hcard : ((Fintype.card (Fin 2) : ℕ) / 2 : ℂ) = 1 := by simp
  have hsum : (∑ i, c i ^ 2) / (4 * (s : ℂ)) = ((-(x 0 ^ 2 + x 1 ^ 2) / (4 * s) : ℝ) : ℂ) := by
    simp only [hc, Fin.sum_univ_two]
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [hcard, cpow_one, hsum, ← ofReal_exp, show (Real.pi : ℂ) / s = ((Real.pi / s : ℝ) : ℂ) by
    push_cast; rfl, ← ofReal_mul, ofReal_re]

/-- The coefficients `bᵢ = t²q^{2i}` of the continuum level. -/
noncomputable def levelCoeff (t : ℝ) (q n : ℕ) (i : Fin n) : ℝ := t ^ 2 * (q : ℝ) ^ (2 * (i : ℕ))

theorem levelCoeff_ge {t : ℝ} {q n : ℕ} (hq : 1 ≤ q) (i : Fin n) : t ^ 2 ≤ levelCoeff t q n i := by
  unfold levelCoeff
  have : (1 : ℝ) ≤ (q : ℝ) ^ (2 * (i : ℕ)) := one_le_pow₀ (by exact_mod_cast hq)
  nlinarith [sq_nonneg t]

/-- **The continuum level `n ≥ 2` is a mixture of Gaussians**:
`K_n(x) = ∫ (4πS(u))⁻¹ e^{-|x|²/(4S(u))} dμ(u)`. -/
theorem continuumLevelKernel_eq_mixture {t : ℝ} (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q) (hn : 2 ≤ n)
    (x : Fin 2 → ℝ) :
    continuumLevelKernel t q n x = ∫ u, (4 * Real.pi * mixScale (levelCoeff t q n) u)⁻¹ *
      Real.exp (-(x 0 ^ 2 + x 1 ^ 2) / (4 * mixScale (levelCoeff t q n) u)) ∂mixLaw n := by
  have hπ := Real.pi_pos
  set b := levelCoeff t q n with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => (sq_nonneg t).trans (levelCoeff_ge hq i)
  have ht2 : 0 < t ^ 2 := by positivity
  set F : (Fin n → ℝ) → (Fin 2 → ℝ) → ℝ := fun u ω =>
    Real.exp (-(mixScale b u * (ω 0 ^ 2 + ω 1 ^ 2))) * Real.cos (ω 0 * x 0 + ω 1 * x 1) with hF
  -- the product is the mixture
  have hprod : ∀ ω : Fin 2 → ℝ, (∏ i ∈ Finset.range n,
      (1 + t ^ 2 * (q : ℝ) ^ (2 * i) * (ω 0 ^ 2 + ω 1 ^ 2))⁻¹) =
      ∫ u, Real.exp (-(mixScale b u * (ω 0 ^ 2 + ω 1 ^ 2))) ∂mixLaw n := by
    intro ω
    rw [integral_mixLaw_exp hb0 (by positivity), Finset.prod_range]
    rfl
  -- integrability on the product
  have hcont : Continuous (Function.uncurry F) := by
    have := continuous_mixScale b
    change Continuous fun p : (Fin n → ℝ) × (Fin 2 → ℝ) => F p.1 p.2
    simp only [hF]
    fun_prop
  have hSpos : ∀ᵐ u ∂mixLaw n, 0 < mixScale b u := by
    filter_upwards [ae_mixLaw_pos n] with u hu
    have i0 : Fin n := ⟨0, by omega⟩
    exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le ht2 (levelCoeff_ge hq i0)) (hu i0))
      (Finset.single_le_sum (f := fun i => b i * u i)
        (fun i _ => mul_nonneg (hb0 i) (hu i).le) (Finset.mem_univ i0))
  have hnormle : ∀ u ω, ‖F u ω‖ ≤ Real.exp (-(mixScale b u * (ω 0 ^ 2 + ω 1 ^ 2))) := by
    intro u ω
    rw [hF, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsec : ∀ u, 0 < mixScale b u → Integrable (F u) := by
    intro u hu
    exact ((gauss_cos_two hu x).1).mono'
      (hcont.comp (Continuous.prodMk_right u)).aestronglyMeasurable
      (Eventually.of_forall (hnormle u))
  have hInt : Integrable (Function.uncurry F) ((mixLaw n).prod volume) := by
    rw [integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨hSpos.mono fun u hu => hsec u hu, ?_⟩
    refine ((integrable_inv_mixScale hn ht2 (levelCoeff_ge hq)).const_mul Real.pi).mono'
      hcont.aestronglyMeasurable.norm.integral_prod_right' ?_
    filter_upwards [hSpos] with u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    calc ∫ ω, ‖F u ω‖ ≤ ∫ ω, Real.exp (-(mixScale b u * (ω 0 ^ 2 + ω 1 ^ 2))) :=
          integral_mono (hsec u hu).norm (gauss_cos_two hu x).1 (hnormle u)
      _ = Real.pi * (mixScale b u)⁻¹ := by
          have h := (gauss_cos_two hu 0).2
          simp only [Pi.zero_apply, mul_zero, add_zero, Real.cos_zero, mul_one, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
            Real.exp_zero] at h
          rw [h, div_eq_mul_inv]
  -- Fubini
  rw [continuumLevelKernel]
  simp_rw [hprod, ← integral_mul_const]
  rw [← integral_integral_swap hInt, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hSpos] with u hu
  simp only [hF] at *
  rw [(gauss_cos_two hu x).2]
  field_simp
  ring

/-! ## The continuum transfer: bounds and the periodization -/

theorem continuumTransfer_factor {h t : ℝ} {q : ℕ} (Θ : Fin 2 → ℝ) (i : ℕ) :
    0 < (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * i)))⁻¹ ∧
      (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * i)))⁻¹ ≤ 1 := by
  have h0 : 0 ≤ (Θ 0 ^ 2 + Θ 1 ^ 2) / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * i)) := by positivity
  exact ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩

theorem continuumTransfer_pos (h t : ℝ) (q n : ℕ) (Θ : Fin 2 → ℝ) :
    0 < continuumTransfer h t q n Θ :=
  Finset.prod_pos fun i _ => (continuumTransfer_factor Θ i).1

theorem continuumTransfer_le_one (h t : ℝ) (q n : ℕ) (Θ : Fin 2 → ℝ) :
    continuumTransfer h t q n Θ ≤ 1 :=
  Finset.prod_le_one (fun i _ => (continuumTransfer_factor Θ i).1.le)
    fun i _ => (continuumTransfer_factor Θ i).2

theorem continuumTransfer_zero (h t : ℝ) (q n : ℕ) : continuumTransfer h t q n 0 = 1 := by
  simp [continuumTransfer]

/-- **The quartic decay**: for `n ≥ 2`, `𝒞_n(Θ)|Θ|⁴ ≤ q²ρ_q⁴`, from the factors `i = 0, 1`. -/
theorem continuumTransfer_le_quartic {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q)
    (hn : 2 ≤ n) (Θ : Fin 2 → ℝ) :
    continuumTransfer h t q n Θ * (Θ 0 ^ 2 + Θ 1 ^ 2) ^ 2 ≤ (q : ℝ) ^ 2 * (q * h / t) ^ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set r := (q * h / t) ^ 2 with hr
  have hr0 : 0 < r := by positivity
  set Y := Θ 0 ^ 2 + Θ 1 ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  rw [continuumTransfer, Finset.prod_range_succ', Finset.prod_range_succ']
  set P := ∏ i ∈ Finset.range m, (1 + Y / (r * (q : ℝ) ^ (2 * (i + 1 + 1))))⁻¹
  have hP0 : 0 ≤ P := Finset.prod_nonneg fun i _ => (continuumTransfer_factor Θ _).1.le
  have hP1 : P ≤ 1 := Finset.prod_le_one (fun i _ => (continuumTransfer_factor Θ _).1.le)
    fun i _ => (continuumTransfer_factor Θ _).2
  simp only [zero_add, mul_one, mul_zero, pow_zero]
  have hA : 0 < 1 + Y / r := by positivity
  have hB : 0 < 1 + Y / (r * (q : ℝ) ^ 2) := by positivity
  have key : (1 + Y / (r * (q : ℝ) ^ 2))⁻¹ * (1 + Y / r)⁻¹ * Y ^ 2 ≤ (q : ℝ) ^ 2 * r ^ 2 := by
    rw [← mul_inv, inv_mul_eq_div, div_le_iff₀ (mul_pos hB hA)]
    have e : (q : ℝ) ^ 2 * r ^ 2 * ((1 + Y / (r * (q : ℝ) ^ 2)) * (1 + Y / r)) =
        (q : ℝ) ^ 2 * r ^ 2 + (q : ℝ) ^ 2 * r * Y + r * Y + Y ^ 2 := by
      field_simp
      ring
    rw [e]
    have : 0 ≤ (q : ℝ) ^ 2 * r ^ 2 + (q : ℝ) ^ 2 * r * Y + r * Y := by positivity
    linarith
  have hr4 : (q * h / t) ^ 4 = r ^ 2 := by rw [hr]; ring
  rw [hr4]
  change P * (1 + Y / (r * (q : ℝ) ^ 2))⁻¹ * (1 + Y / r)⁻¹ * Y ^ 2 ≤ (q : ℝ) ^ 2 * r ^ 2
  calc P * (1 + Y / (r * (q : ℝ) ^ 2))⁻¹ * (1 + Y / r)⁻¹ * Y ^ 2
      = P * ((1 + Y / (r * (q : ℝ) ^ 2))⁻¹ * (1 + Y / r)⁻¹ * Y ^ 2) := by ring
    _ ≤ 1 * ((q : ℝ) ^ 2 * r ^ 2) :=
        mul_le_mul hP1 key (by positivity) zero_le_one
    _ = (q : ℝ) ^ 2 * r ^ 2 := one_mul _

/-- On `Π`, `|Θ + 2πk|² ≥ π²‖k‖²` (the sup norm of `k`). -/
theorem normSq_add_two_pi_ge {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) (k : Zd 2) :
    Real.pi ^ 2 * ‖k‖ ^ 2 ≤
      (Θ 0 + 2 * Real.pi * k 0) ^ 2 + (Θ 1 + 2 * Real.pi * k 1) ^ 2 := by
  have hπ := Real.pi_pos
  have hc : ∀ i, (Real.pi * k i) ^ 2 ≤ (Θ i + 2 * Real.pi * k i) ^ 2 := by
    intro i
    have hΘi : |Θ i| ≤ Real.pi := abs_le.2 (hΘ i (Set.mem_univ i))
    have hle : Real.pi * |(k i : ℝ)| ≤ |Θ i + 2 * Real.pi * k i| := by
      rcases eq_or_ne (k i) 0 with h0 | h0
      · simp [h0]
      have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by exact_mod_cast Int.one_le_abs h0
      have h2 : |2 * Real.pi * (k i : ℝ)| ≤ |Θ i + 2 * Real.pi * k i| + |Θ i| := by
        have := abs_sub (Θ i + 2 * Real.pi * k i) (Θ i)
        rwa [add_sub_cancel_left] at this
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos hπ] at h2
      nlinarith
    calc (Real.pi * k i) ^ 2 = (Real.pi * |(k i : ℝ)|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
      _ ≤ |Θ i + 2 * Real.pi * k i| ^ 2 := pow_le_pow_left₀ (by positivity) hle 2
      _ = (Θ i + 2 * Real.pi * k i) ^ 2 := sq_abs _
  have hn : ‖k‖ ≤ Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
    rw [Int.norm_eq_abs]
    refine Real.abs_le_sqrt ?_
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      nlinarith [sq_nonneg ((k 0 : ℤ) : ℝ), sq_nonneg ((k 1 : ℤ) : ℝ)]
  have hn2 : ‖k‖ ^ 2 ≤ (k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2 := by
    calc ‖k‖ ^ 2 ≤ Real.sqrt ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = _ := Real.sq_sqrt (by positivity)
  have h0 := hc 0
  have h1 := hc 1
  nlinarith

/-- **The periodization is dominated on `Π`**: for `n ≥ 2`, `Θ ∈ Π` and `k ≠ 0`,
`𝒞_n(Θ + 2πk) ≤ q²ρ_q⁴π⁻⁴‖k‖⁻⁴`. -/
theorem continuumTransfer_shift_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q)
    (hn : 2 ≤ n) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) {k : Zd 2} (hk : k ≠ 0) :
    continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i) ≤
      (q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4 * ‖k‖ ^ (-(4 : ℝ)) := by
  have hπ := Real.pi_pos
  have hk1 : 0 < ‖k‖ := norm_pos_iff.2 hk
  have hY := normSq_add_two_pi_ge hΘ k
  have hq4 := continuumTransfer_le_quartic hh ht hq hn (fun i => Θ i + 2 * Real.pi * k i)
  set Y := (Θ 0 + 2 * Real.pi * k 0) ^ 2 + (Θ 1 + 2 * Real.pi * k 1) ^ 2
  set C := continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i)
  have hC0 : 0 ≤ C := (continuumTransfer_pos _ _ _ _ _).le
  have hp : 0 < Real.pi ^ 2 * ‖k‖ ^ 2 := by positivity
  rw [Real.rpow_neg (norm_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
  have : (Real.pi ^ 2 * ‖k‖ ^ 2) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hp.le hY 2
  calc C * (Real.pi ^ 4 * ‖k‖ ^ 4) = C * (Real.pi ^ 2 * ‖k‖ ^ 2) ^ 2 := by ring
    _ ≤ C * Y ^ 2 := mul_le_mul_of_nonneg_left this hC0
    _ ≤ _ := hq4

/-- `q²ρ_q⁴π⁻⁴‖k‖⁻⁴`, plus `1` at `k = 0`, is summable on `ℤ²`. -/
theorem summable_shift_bound (B : ℝ) :
    Summable fun k : Zd 2 => B * ‖k‖ ^ (-(4 : ℝ)) + if k = 0 then 1 else 0 :=
  ((EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).mul_left B).add
    (hasSum_ite_eq (0 : Zd 2) (1 : ℝ)).summable

/-- **The periodization converges on `Π`**, `n ≥ 2`. -/
theorem summable_continuumTransfer_shift_box {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ}
    (hq : 1 ≤ q) (hn : 2 ≤ n) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    Summable fun k : Zd 2 => continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i) := by
  refine (summable_shift_bound ((q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4)).of_nonneg_of_le
    (fun k => (continuumTransfer_pos _ _ _ _ _).le) fun k => ?_
  rcases eq_or_ne k 0 with rfl | hk
  · rw [if_pos rfl]
    have := continuumTransfer_le_one h t q n (fun i => Θ i + 2 * Real.pi * (0 : Zd 2) i)
    have : 0 ≤ (q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4 * ‖(0 : Zd 2)‖ ^ (-(4 : ℝ)) := by
      simp [Real.zero_rpow (by norm_num : (-(4 : ℝ)) ≠ 0)]
    linarith
  · rw [if_neg hk, add_zero]
    exact continuumTransfer_shift_le hh ht hq hn hΘ hk

/-- **The periodization converges at every `Θ`**, `n ≥ 2`: an integer translation moves `Θ` into
`Π`. -/
theorem summable_continuumTransfer_shift {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ}
    (hq : 1 ≤ q) (hn : 2 ≤ n) (Θ : Fin 2 → ℝ) :
    Summable fun k : Zd 2 => continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i) := by
  have hπ := Real.pi_pos
  set m : Zd 2 := fun i => round (Θ i / (2 * Real.pi)) with hm
  set Θ' : Fin 2 → ℝ := fun i => Θ i - 2 * Real.pi * m i with hΘ'
  have hbox : Θ' ∈ phaseBox := by
    intro i _
    have h := abs_sub_round (Θ i / (2 * Real.pi))
    have e : Θ' i = 2 * Real.pi * (Θ i / (2 * Real.pi) - round (Θ i / (2 * Real.pi))) := by
      simp only [hΘ', hm]
      field_simp
    have h2 : |Θ' i| ≤ Real.pi := by
      rw [e, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    exact abs_le.1 h2
  have hs := (summable_continuumTransfer_shift_box hh ht hq hn hbox)
  rw [← (Equiv.addRight m).summable_iff] at hs
  refine hs.congr fun k => ?_
  simp only [Function.comp_apply, Equiv.coe_addRight, Pi.add_apply, Int.cast_add, hΘ']
  congr 1
  funext i
  ring

/-! ## The Poisson form -/

/-- In the coarse variable, the mixture's product is `𝒞_n`:
`∏ᵢ (1 + t²q^{2i}|Θ|²/(qⁿh)²)⁻¹ = ∏ᵢ (1 + |Θ|²/(ρ_q²q^{2i}))⁻¹`, read in reverse order. -/
theorem prod_levelCoeff_eq {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q)
    (Θ : Fin 2 → ℝ) :
    ∏ i : Fin n, (1 + levelCoeff t q n i * ((Θ 0 ^ 2 + Θ 1 ^ 2) / ((q : ℝ) ^ n * h) ^ 2))⁻¹ =
      continuumTransfer h t q n Θ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set Y := Θ 0 ^ 2 + Θ 1 ^ 2
  simp only [levelCoeff]
  rw [← Finset.prod_range
      (fun i => (1 + t ^ 2 * (q : ℝ) ^ (2 * i) * (Y / ((q : ℝ) ^ n * h) ^ 2))⁻¹),
    continuumTransfer, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  set m := n - 1 - j with hm
  have hqn : (q : ℝ) ^ n = (q : ℝ) ^ m * (q : ℝ) ^ j * q := by
    rw [← pow_add, ← pow_succ]; congr 1; omega
  rw [hqn]
  congr 2
  field_simp
  ring

/-- `S > 0` almost surely. -/
theorem ae_mixScale_levelCoeff_pos {t : ℝ} (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∀ᵐ u ∂mixLaw n, 0 < mixScale (levelCoeff t q n) u := by
  filter_upwards [ae_mixLaw_pos n] with u hu
  have i0 : Fin n := ⟨0, by omega⟩
  have hb0 : ∀ i, 0 ≤ levelCoeff t q n i := fun i => (sq_nonneg t).trans (levelCoeff_ge hq i)
  exact lt_of_lt_of_le (mul_pos (lt_of_lt_of_le (by positivity) (levelCoeff_ge hq i0)) (hu i0))
    (Finset.single_le_sum (f := fun i => levelCoeff t q n i * u i)
      (fun i _ => mul_nonneg (hb0 i) (hu i).le) (Finset.mem_univ i0))

/-- Nonnegative integrable functions whose integrals have a finite sum in `[0, ∞]` have summable
integrals. -/
theorem summable_integral_of_lintegral {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ι → α → ℝ} (hF0 : ∀ i, 0 ≤ᵐ[μ] F i) (hFm : ∀ i, AEStronglyMeasurable (F i) μ)
    (hfin : ∑' i, ∫⁻ a, ENNReal.ofReal (F i a) ∂μ ≠ ⊤) :
    Summable fun i => ∫ a, F i a ∂μ := by
  have e : ∀ i, ∫ a, F i a ∂μ = (∫⁻ a, ENNReal.ofReal (F i a) ∂μ).toReal := fun i =>
    integral_eq_lintegral_of_nonneg_ae (hF0 i) (hFm i)
  simp_rw [e]
  exact ENNReal.summable_toReal hfin

/-- **`def:computed-pyramid-levels`, the claim in its annotation** (read by the proof of
`prop:transfer-uniformly-close`). For `n ≥ 2`, `h, t > 0` and an integer `q ≥ 1`: the samples of
the continuum level `n` on `qⁿhℤ²` are nonnegative and summable with a positive sum; at every
`Θ ∈ ℝ²` the periodization `∑_k 𝒞_n(Θ + 2πk)` converges and
`𝒮̂_n(Θ) = ∑_k 𝒞_n(Θ + 2πk) / ∑_k 𝒞_n(2πk)`. The skeleton asked `q ≥ 2`, which the proof does
not read (a strengthening, 2026-11-15). -/
theorem sampledLevel_summable_poisson {q n : ℕ} (hq1 : 1 ≤ q) (hn : 2 ≤ n) {h t : ℝ}
    (hh : 0 < h) (ht : 0 < t) :
    (∀ k : Zd 2, 0 ≤ continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i) ∧
      Summable (fun k : Zd 2 => continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i) ∧
      0 < ∑' k : Zd 2, continuumLevelKernel t q n (fun i => (q : ℝ) ^ n * h * k i) ∧
      ∀ Θ : Fin 2 → ℝ,
        Summable (fun k : Zd 2 =>
          continuumTransfer h t q n fun i => Θ i + 2 * Real.pi * k i) ∧
        gridFourier (sampledLevel h t q n) Θ =
          (((∑' k : Zd 2, continuumTransfer h t q n fun i => Θ i + 2 * Real.pi * k i) /
            ∑' k : Zd 2, continuumTransfer h t q n fun i => 2 * Real.pi * k i : ℝ) : ℂ) := by
  have hπ := Real.pi_pos
  set L : ℝ := (q : ℝ) ^ n * h with hL
  have hL0 : 0 < L := by positivity
  set b := levelCoeff t q n with hbdef
  have hb0 : ∀ i, 0 ≤ b i := fun i => (sq_nonneg t).trans (levelCoeff_ge hq1 i)
  set S := mixScale b with hSdef
  have hSm : Measurable S := (continuous_mixScale b).measurable
  have hSpos : ∀ᵐ u ∂mixLaw n, 0 < S u := ae_mixScale_levelCoeff_pos ht hq1 (by omega)
  have hSint : Integrable (fun u => (S u)⁻¹) (mixLaw n) :=
    integrable_inv_mixScale hn (by positivity) (levelCoeff_ge hq1)
  -- the samples as integrals
  set G : Zd 2 → (Fin n → ℝ) → ℝ := fun k u =>
    (4 * Real.pi * S u)⁻¹ * Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * S u)) with hG
  have hK : ∀ k : Zd 2, continuumLevelKernel t q n (fun i => (q : ℝ) ^ n * h * k i) =
      ∫ u, G k u ∂mixLaw n := fun k => continuumLevelKernel_eq_mixture ht hq1 hn _
  have hG0 : ∀ k, 0 ≤ᵐ[mixLaw n] G k := fun k => by
    filter_upwards [hSpos] with u hu
    simp only [hG, Pi.zero_apply]
    positivity
  have hGm : ∀ k, AEStronglyMeasurable (G k) (mixLaw n) := fun k => by
    simp only [hG]
    exact (by fun_prop : Measurable fun u => (4 * Real.pi * S u)⁻¹ *
      Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * S u))).aestronglyMeasurable
  have hGi : ∀ k, Integrable (G k) (mixLaw n) := fun k => by
    refine (hSint.const_mul (4 * Real.pi)⁻¹).mono' (hGm k) ?_
    filter_upwards [hSpos] with u hu
    have hnum : -((L * k 0) ^ 2 + (L * k 1) ^ 2) ≤ 0 := by
      have := sq_nonneg (L * k 0); have := sq_nonneg (L * k 1); linarith
    have he : Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * S u)) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hnum (by positivity))
    rw [Real.norm_of_nonneg (by simp only [hG]; positivity)]
    change (4 * Real.pi * S u)⁻¹ * _ ≤ _
    calc (4 * Real.pi * S u)⁻¹ * Real.exp (-((L * k 0) ^ 2 + (L * k 1) ^ 2) / (4 * S u))
        ≤ (4 * Real.pi * S u)⁻¹ * 1 := mul_le_mul_of_nonneg_left he (by positivity)
      _ = (4 * Real.pi)⁻¹ * (S u)⁻¹ := by rw [mul_one, mul_inv]
  -- the Gaussian sums, pointwise
  set H : (Fin 2 → ℝ) → Zd 2 → (Fin n → ℝ) → ℝ := fun Θ j u =>
    Real.exp (-(S u * (((Θ 0 + 2 * Real.pi * j 0) ^ 2 + (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2)))
    with hH
  have hpt : ∀ Θ u, 0 < S u → Summable (fun k => G k u) ∧ Summable (fun j => H Θ j u) ∧
      ∑' k, (G k u : ℂ) * cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I) =
        (((L ^ 2)⁻¹ * ∑' j, H Θ j u : ℝ) : ℂ) := by
    intro Θ u hu
    obtain ⟨h1, h2, h3⟩ := tsum_gauss_phase_two hu hL0 Θ
    refine ⟨h1.mul_left _, h2, ?_⟩
    simp only [hG, hH]
    simp_rw [ofReal_mul, mul_assoc]
    rw [tsum_mul_left, h3, ofReal_tsum]
    have hS0 : (S u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hL0' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    push_cast
    field_simp
  -- the integrals of the Gaussian sums' terms
  have hHint : ∀ Θ j, ∫ u, H Θ j u ∂mixLaw n =
      continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * j i) := by
    intro Θ j
    simp only [hH]
    rw [integral_mixLaw_exp hb0 (by positivity)]
    have e := prod_levelCoeff_eq (n := n) hh ht hq1 (fun i => Θ i + 2 * Real.pi * j i)
    rw [← e]
  have hHi : ∀ Θ j, Integrable (H Θ j) (mixLaw n) := by
    intro Θ j
    refine (integrable_const (1 : ℝ)).mono' ?_ ?_
    · simp only [hH]
      exact (by fun_prop : Measurable fun u => Real.exp (-(S u * (((Θ 0 + 2 * Real.pi * j 0) ^ 2 +
        (Θ 1 + 2 * Real.pi * j 1) ^ 2) / L ^ 2)))).aestronglyMeasurable
    filter_upwards [hSpos] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hHsum : ∀ Θ, Summable fun j => ∫ u, H Θ j u ∂mixLaw n := fun Θ => by
    simp_rw [hHint]
    exact summable_continuumTransfer_shift hh ht hq1 hn Θ
  -- the samples are summable
  have hsumK : Summable fun k => ∫ u, G k u ∂mixLaw n := by
    refine summable_integral_of_lintegral hG0 hGm ?_
    have hr : ∀ᵐ u ∂mixLaw n, ∑' k, ENNReal.ofReal (G k u) =
        ∑' j, ENNReal.ofReal ((L ^ 2)⁻¹ * H 0 j u) := by
      filter_upwards [hSpos] with u hu
      obtain ⟨h1, h2, h3⟩ := hpt 0 u hu
      have h3' : ∑' k, G k u = (L ^ 2)⁻¹ * ∑' j, H 0 j u := by
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
          Complex.exp_zero, mul_one] at h3
        exact_mod_cast h3
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by simp only [hG]; positivity) h1, h3',
        ← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun j => mul_nonneg (by positivity) (Real.exp_pos _).le) (h2.mul_left _)]
    rw [← lintegral_tsum fun k => (hGm k).aemeasurable.ennreal_ofReal, lintegral_congr_ae hr,
      lintegral_tsum fun j =>
        ((hHi 0 j).const_mul _).aestronglyMeasurable.aemeasurable.ennreal_ofReal]
    have e : ∀ j, ∫⁻ u, ENNReal.ofReal ((L ^ 2)⁻¹ * H 0 j u) ∂mixLaw n =
        ENNReal.ofReal ((L ^ 2)⁻¹ * ∫ u, H 0 j u ∂mixLaw n) := fun j => by
      rw [← integral_const_mul]
      exact (ofReal_integral_eq_lintegral_ofReal ((hHi 0 j).const_mul _)
        (Eventually.of_forall fun u => mul_nonneg (by positivity) (Real.exp_pos _).le)).symm
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => mul_nonneg (by positivity)
      (integral_nonneg fun u => (Real.exp_pos _).le)) ((hHsum 0).mul_left _)]
    exact ENNReal.ofReal_ne_top
  -- the Poisson form, as a complex identity
  have hpois : ∀ Θ : Fin 2 → ℝ,
      ∑' k : Zd 2, ((continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i : ℝ) : ℂ) *
          cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I) =
        (((L ^ 2)⁻¹ * ∑' j : Zd 2, continuumTransfer h t q n
          (fun i => Θ i + 2 * Real.pi * j i) : ℝ) : ℂ) := by
    intro Θ
    have hnorm : ∀ k, ∫ u, ‖(G k u : ℂ) * cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)‖ ∂mixLaw n =
        ∫ u, G k u ∂mixLaw n := fun k => by
      refine integral_congr_ae ?_
      filter_upwards [hG0 k] with u hu
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hu]
    calc ∑' k : Zd 2, ((continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i : ℝ) : ℂ) *
          cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)
        = ∑' k : Zd 2, ∫ u, (G k u : ℂ) * cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)
            ∂mixLaw n := by
          refine tsum_congr fun k => ?_
          rw [hK, integral_mul_const, integral_complex_ofReal]
      _ = ∫ u, ∑' k : Zd 2, (G k u : ℂ) * cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)
            ∂mixLaw n :=
          integral_tsum_of_summable_integral_norm (fun k => (hGi k).ofReal.mul_const _)
            (hsumK.congr fun k => (hnorm k).symm)
      _ = ∫ u, (((L ^ 2)⁻¹ * ∑' j, H Θ j u : ℝ) : ℂ) ∂mixLaw n := by
          refine integral_congr_ae ?_
          filter_upwards [hSpos] with u hu
          exact (hpt Θ u hu).2.2
      _ = (((L ^ 2)⁻¹ * ∑' j, ∫ u, H Θ j u ∂mixLaw n : ℝ) : ℂ) := by
          rw [integral_complex_ofReal, integral_const_mul, ← integral_tsum_of_summable_integral_norm
            (hHi Θ) ((hHsum Θ).congr fun j => integral_congr_ae (Eventually.of_forall fun u =>
              (Real.norm_of_nonneg (show 0 ≤ H Θ j u from (Real.exp_pos _).le)).symm))]
      _ = _ := by simp_rw [hHint]
  -- the mass
  have hmass : ∑' k : Zd 2, continuumLevelKernel t q n (fun i => (q : ℝ) ^ n * h * k i) =
      (L ^ 2)⁻¹ * ∑' j : Zd 2, continuumTransfer h t q n (fun i => 2 * Real.pi * j i) := by
    have h0 := hpois 0
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
      Complex.exp_zero, mul_one, zero_add] at h0
    rw [← ofReal_tsum] at h0
    exact_mod_cast h0
  have hP0 : 0 < ∑' j : Zd 2, continuumTransfer h t q n (fun i => 2 * Real.pi * j i) := by
    have hs := summable_continuumTransfer_shift hh ht hq1 hn 0
    simp only [Pi.zero_apply, zero_add] at hs
    exact hs.tsum_pos (fun j => (continuumTransfer_pos _ _ _ _ _).le) 0
      (continuumTransfer_pos _ _ _ _ _)
  refine ⟨fun k => (hK k).symm ▸ integral_nonneg_of_ae (hG0 k),
    (hsumK.congr fun k => (hK k).symm), ?_, fun Θ => ⟨summable_continuumTransfer_shift hh ht hq1
      hn Θ, ?_⟩⟩
  · rw [hmass]; positivity
  · rw [gridFourier]
    have e : ∀ k : Zd 2, ((sampledLevel h t q n k : ℝ) : ℂ) *
        cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I) =
        (((∑' j : Zd 2, continuumLevelKernel t q n (fun i => (q : ℝ) ^ n * h * j i))⁻¹ : ℝ) : ℂ) *
          (((continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i : ℝ) : ℂ) *
            cexp (((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)) := fun k => by
      rw [sampledLevel]; push_cast; ring
    simp_rw [e]
    rw [tsum_mul_left, hpois Θ, hmass]
    have hL2 : L ^ 2 ≠ 0 := by positivity
    have hLc : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
    push_cast
    field_simp

end Pyramids
