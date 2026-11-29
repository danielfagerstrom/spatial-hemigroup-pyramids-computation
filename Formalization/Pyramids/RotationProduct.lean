/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import AffineHemigroup.FrameFamilies
import AffineHemigroup.Orbits
import AffineHemigroup.RayFamilies

/-!
# `lem:rotation-invariant-product` and `lem:rotation-invariant-image`

Blueprint: `blueprint/src/parts/07-computation.tex`. Wave 2, group J, Q-0281.

A rotation-invariant probability measure has the transform `F(|ω|²)` with `F` real, continuous,
`F(0) = 1` and `|F| ≤ 1`. For a product law `F(x + y) = F(x)F(y)`, so `F(u) = e^{-bu}`: the
Herschel–Maxwell argument, as in `prop:frame-families`(3). For the image `B_*(ν₁ ⊗ ⋯ ⊗ ν_d)` the
transform reads `F(⟨ζ, Mζ⟩) = ∏ᵢ φᵢ(ζᵢ)` with `M = (BᵀB)⁻¹`. If `M` is diagonal the identity is the
product case after rescaling the factors; otherwise `F(p) = F(p')` whenever `|p - p'| ≤ k(p + p')`,
`k ∈ (0,1)`, so `F` is constant on `(0,∞)`, and continuity at `0` makes it `1`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Matrix ProbabilityTheory Complex
open scoped Topology MatrixOrder RealInnerProductSpace ENNReal

variable {d : ℕ}

/-! ## The radial profile of a rotation-invariant law -/

theorem norm_smul_ebasis_zero [NeZero d] (r : ℝ) : ‖r • ebasis (0 : Fin d)‖ = |r| := by
  simp [ebasis, norm_smul]

section Profile

variable [NeZero d] {μ : Measure (Rd d)} [IsProbabilityMeasure μ] (hrot : IsRotationInvariant μ)
include hrot

/-- The profile `F(u) := Re μ̂(√u e₀)`. -/
noncomputable def rprof (μ : Measure (Rd d)) (u : ℝ) : ℝ :=
  (charFun μ (Real.sqrt u • ebasis (0 : Fin d))).re

omit hrot in
theorem continuous_rprof : Continuous (rprof μ) :=
  Complex.continuous_re.comp ((continuous_charFun (μ := μ)).comp
    (Real.continuous_sqrt.smul continuous_const))

omit hrot in
theorem rprof_zero : rprof μ 0 = 1 := by
  simp [rprof, charFun_zero]

omit hrot in
theorem rprof_le_one (u : ℝ) : |rprof μ u| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_charFun_le_one _)

omit [IsProbabilityMeasure μ] in
/-- **`μ̂(ω) = F(|ω|²)`**, `F` real. -/
theorem charFun_eq_rprof (ω : Rd d) : charFun μ ω = (rprof μ (‖ω‖ ^ 2) : ℂ) := by
  have h1 : charFun μ ω = charFun μ (Real.sqrt (‖ω‖ ^ 2) • ebasis (0 : Fin d)) := by
    refine charFun_eq_of_norm_eq hrot ?_
    rw [norm_smul_ebasis_zero, Real.sqrt_sq (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
  rw [h1, rprof]
  set v := Real.sqrt (‖ω‖ ^ 2) • ebasis (0 : Fin d)
  have hreal : (charFun μ v).im = 0 := by
    have hneg : charFun μ (-v) = charFun μ v := charFun_eq_of_norm_eq hrot (norm_neg v)
    rw [charFun_neg] at hneg
    have := congrArg Complex.im hneg
    simp only [Complex.conj_im] at this
    linarith
  apply Complex.ext <;> simp [hreal]

end Profile

/-! ## `lem:rotation-invariant-product` -/

/-- **A multiplicative continuous `F ≤ 1` on `[0,∞)` with `F(0) = 1` is `e^{-bu}`, `b ≥ 0`.** The
Herschel–Maxwell step, as in `prop:frame-families`(3). Mathlib types only. -/
theorem mul_profile_exp {F : ℝ → ℝ} (hFc : Continuous F) (hF0 : F 0 = 1)
    (hFle : ∀ u, F u ≤ 1) (hmul : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x + y) = F x * F y) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ u, 0 ≤ u → F u = Real.exp (-(b * u)) := by
  have hFnn : ∀ u, 0 ≤ u → 0 ≤ F u := by
    intro u hu
    have := hmul (u / 2) (u / 2) (by positivity) (by positivity)
    rw [add_halves] at this
    rw [this]
    exact mul_self_nonneg _
  have hFpos : ∀ u, 0 ≤ u → 0 < F u := by
    intro u hu
    refine lt_of_le_of_ne (hFnn u hu) fun h0 => ?_
    have hzero : ∀ n : ℕ, F (u / 2 ^ n) = 0 := by
      intro n
      induction n with
      | zero => simpa using h0.symm
      | succ n ih =>
        have := hmul (u / 2 ^ (n + 1)) (u / 2 ^ (n + 1)) (by positivity) (by positivity)
        have he : u / 2 ^ (n + 1) + u / 2 ^ (n + 1) = u / 2 ^ n := by
          rw [pow_succ]; field_simp; ring
        rw [he, ih] at this
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (by rw [sq]; exact this.symm)
    have hlim : Tendsto (fun n : ℕ => F (u / 2 ^ n)) atTop (𝓝 (F 0)) := by
      refine (hFc.tendsto 0).comp ?_
      have : Tendsto (fun n : ℕ => u * (1 / 2) ^ n) atTop (𝓝 (u * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul u
      rw [mul_zero] at this
      refine this.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    simp only [hzero] at hlim
    rw [hF0] at hlim
    exact one_ne_zero (tendsto_nhds_unique hlim tendsto_const_nhds)
  set G : ℝ → ℝ := fun u => -Real.log (F u) with hGdef
  have hGlin := additive_nonneg_linear G
    (fun u hu => by
      simp only [hGdef, neg_nonneg]
      exact Real.log_nonpos (hFnn u hu) (hFle u))
    ((Real.continuousAt_log (hFpos 0 le_rfl).ne').comp (hFc.continuousAt)).neg.continuousWithinAt
    (fun x y hx hy => by
      simp only [hGdef]
      rw [hmul x y hx hy, Real.log_mul (hFpos x hx).ne' (hFpos y hy).ne']
      ring)
  refine ⟨G 1, ?_, fun u hu => ?_⟩
  · simp only [hGdef, neg_nonneg]
    exact Real.log_nonpos (hFnn 1 zero_le_one) (hFle 1)
  · have h := hGlin u hu
    simp only [hGdef] at h
    rw [← h, neg_neg, Real.exp_log (hFpos u hu)]

/-- A product law that is rotation invariant has the transform `e^{-b|ω|²}`, `b ≥ 0`. -/
theorem prodLaw_rot_charFun (hd : 2 ≤ d) (ν : Fin d → Measure ℝ)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (hrot : IsRotationInvariant (prodLaw ν)) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ ω : Rd d, charFun (prodLaw ν) ω = ((Real.exp (-(b * ‖ω‖ ^ 2)) : ℝ) : ℂ) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI := isProbabilityMeasure_prodLaw ν hν
  set i0 : Fin d := ⟨0, by omega⟩ with hi0
  set i1 : Fin d := ⟨1, by omega⟩ with hi1
  have h01 : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
  set F := rprof (prodLaw ν) with hF
  have hψ : ∀ ω : Rd d, charFun (prodLaw ν) ω = ∏ i, charFun (ν i) (ω i) :=
    charFun_prodLaw ν hν
  have hφ0 : ∀ i, charFun (ν i) 0 = 1 := fun i => by haveI := hν i; simp [charFun_zero]
  have hφ : ∀ i (t : ℝ), charFun (ν i) t = (F (t ^ 2) : ℂ) := by
    intro i t
    rw [← prod_smul_ebasis (fun j => charFun (ν j)) hφ0 t i, ← hψ,
      charFun_eq_rprof hrot]
    congr 2
    simp [ebasis, norm_smul, sq_abs]
  have hmul : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → F (x + y) = F x * F y := by
    intro x y hx hy
    have h := hψ (Real.sqrt x • ebasis i0 + Real.sqrt y • ebasis i1)
    rw [charFun_eq_rprof hrot, norm_smul_ebasis_add_smul_ebasis h01, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hx, Real.sq_sqrt hy, Finset.prod_eq_mul i0 i1 h01] at h
    · have e0 : (Real.sqrt x • ebasis i0 + Real.sqrt y • ebasis i1) i0 = Real.sqrt x := by
        simp [ebasis, h01]
      have e1 : (Real.sqrt x • ebasis i0 + Real.sqrt y • ebasis i1) i1 = Real.sqrt y := by
        simp [ebasis, Ne.symm h01]
      rw [e0, e1, hφ, hφ, Real.sq_sqrt hx, Real.sq_sqrt hy] at h
      exact_mod_cast h
    · intro c _ hc
      have : (Real.sqrt x • ebasis i0 + Real.sqrt y • ebasis i1) c = 0 := by
        simp [ebasis, hc.1, hc.2]
      rw [this, hφ0]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨b, hb, hexp⟩ := mul_profile_exp continuous_rprof rprof_zero
    (fun u => (le_abs_self _).trans (rprof_le_one u)) hmul
  refine ⟨b, hb, fun ω => ?_⟩
  rw [charFun_eq_rprof hrot, hexp _ (by positivity)]

/-- **`lem:rotation-invariant-product`**: for `d ≥ 2`, a product `ν₁ ⊗ ⋯ ⊗ ν_d` of probability
measures on `ℝ` that is invariant under `O(d)` is the centred Gaussian law with covariance `2bI` for
some `b ≥ 0` (the point mass `δ₀` when `b = 0`). -/
theorem rotation_invariant_product (hd : 2 ≤ d) (ν : Fin d → Measure ℝ)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (hrot : IsRotationInvariant (prodLaw ν)) :
    ∃ b : ℝ, 0 ≤ b ∧ prodLaw ν = multivariateGaussian 0 ((2 * b) • (1 : Mat d)) ∧
      (b = 0 → prodLaw ν = Measure.dirac 0) := by
  haveI := isProbabilityMeasure_prodLaw ν hν
  obtain ⟨b, hb, hcf⟩ := prodLaw_rot_charFun hd ν hν hrot
  refine ⟨b, hb, Measure.ext_of_charFun (funext fun ω => ?_), fun hb0 => ?_⟩
  · rw [hcf, charFun_gaussian_smul_one hb]
  · refine Measure.ext_of_charFun (funext fun ω => ?_)
    rw [hcf, hb0, charFun_dirac]
    simp

end Pyramids
