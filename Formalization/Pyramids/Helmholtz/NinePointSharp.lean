/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Helmholtz

/-!
# `prop:nine-point-family-sharp`: at index `1` the order `ρ²` is sharp

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:nine-point-family-sharp`, chapter 5.
Wave 2c: `nine_point_family_sharp` moved here from `PyramidsSkeleton.Ch05Helmholtz`, its
statement unchanged.

## The route

The printed one. At the phase `θ = hω`, `t²D_9(ω) = Φ_9(θ)/ρ²` with `ρ = h/t`, so the transfer is
`ρ²/(ρ² + Φ_9(θ))`, and its distance to `ρ²/Φ_9(θ)` is `ρ⁴/(Φ_9(θ)(ρ² + Φ_9(θ))) ≤ ρ⁴/Φ_9(θ)²`.
The two phases are `(π, 0)`, where `Φ_9 = 4`, and `(π/√2)(1, 1)`, where `Φ_9 = F(cos(π/√2))` with
`F(z) = 10/3 - 8z/3 - 2z²/3`, `-1 ≤ cos(π/√2) < -1/2`, so `9/2 < Φ_9 ≤ 16/3`. The bound
`3ρ²/190` follows.
-/

namespace Pyramids

open Filter Asymptotics
open scoped Topology

/-- `D_9(θ/h) = h⁻²Φ_9(θ)`. -/
theorem ninePointSymbol_smul_inv {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    ninePointSymbol h (h⁻¹ • θ) = (h ^ 2)⁻¹ * ninePointPhase θ := by
  simp only [ninePointSymbol, ninePointPhase, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hh]

/-- `cos(π/√2) < -1/2`: `2π/3 < π/√2 < π`. -/
theorem cos_pi_div_sqrt_two_lt : Real.cos (Real.pi / Real.sqrt 2) < -1 / 2 := by
  have hs : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hs1 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs0 : 0 < Real.sqrt 2 := by linarith
  have hpi := Real.pi_pos
  have h1 : 2 * Real.pi / 3 < Real.pi / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num) hs0]
    nlinarith
  have h2 : Real.pi / Real.sqrt 2 ≤ Real.pi := by
    rw [div_le_iff₀ hs0]
    nlinarith
  have h3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  rw [← h3]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1

/-- The two phases: `Φ_9(π, 0) = 4` and `9/2 < Φ_9((π/√2)(1, 1)) ≤ 16/3`. -/
theorem ninePointPhase_axis : ninePointPhase ![Real.pi, 0] = 4 := by
  simp only [ninePointPhase, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi,
    Real.cos_zero]
  norm_num

theorem ninePointPhase_diag :
    9 / 2 < ninePointPhase ![Real.pi / Real.sqrt 2, Real.pi / Real.sqrt 2] ∧
      ninePointPhase ![Real.pi / Real.sqrt 2, Real.pi / Real.sqrt 2] ≤ 16 / 3 := by
  simp only [ninePointPhase, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc := cos_pi_div_sqrt_two_lt
  have hc1 := Real.neg_one_le_cos (Real.pi / Real.sqrt 2)
  constructor <;> nlinarith

theorem sq_pi_div_sqrt_two_add :
    (Real.pi / Real.sqrt 2) ^ 2 + (Real.pi / Real.sqrt 2) ^ 2 = Real.pi ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  ring

/-- **`prop:nine-point-family-sharp`.** At `γ = 1`: at a fixed phase `θ` with `Φ_9(θ) > 0`,
`(1 + t²D_9(θ/h))⁻¹ = ρ²/Φ_9(θ) + O(ρ⁴)` as `ρ = h/t → 0`; `Φ_9` is not constant on the circle
`|θ| = π`; and there is `c > 0` such that for every `0 < ρ ≤ 1` some `ω`, `ω'` with
`|ω| = |ω'| = π/h` have `|(1 + t²D_9(ω))⁻¹ - (1 + t²D_9(ω'))⁻¹| ≥ cρ²`. -/
theorem nine_point_family_sharp :
    (∀ h : ℝ, 0 < h → ∀ θ : Fin 2 → ℝ, 0 < ninePointPhase θ →
      (fun ρ : ℝ => (1 + (h / ρ) ^ 2 * ninePointSymbol h (h⁻¹ • θ))⁻¹ - ρ ^ 2 / ninePointPhase θ)
        =O[𝓝[>] 0] fun ρ : ℝ => ρ ^ 4) ∧
      (∃ θ θ' : Fin 2 → ℝ, θ 0 ^ 2 + θ 1 ^ 2 = Real.pi ^ 2 ∧ θ' 0 ^ 2 + θ' 1 ^ 2 = Real.pi ^ 2 ∧
        ninePointPhase θ ≠ ninePointPhase θ') ∧
      ∃ c : ℝ, 0 < c ∧ ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ 1 →
        ∃ ω ω' : Fin 2 → ℝ, ω 0 ^ 2 + ω 1 ^ 2 = (Real.pi / h) ^ 2 ∧
          ω' 0 ^ 2 + ω' 1 ^ 2 = (Real.pi / h) ^ 2 ∧
          c * (h / t) ^ 2 ≤
            |(1 + t ^ 2 * ninePointSymbol h ω)⁻¹ - (1 + t ^ 2 * ninePointSymbol h ω')⁻¹| := by
  obtain ⟨hd1, hd2⟩ := ninePointPhase_diag
  refine ⟨fun h hh θ hθ => ?_, ⟨![Real.pi, 0], ![Real.pi / Real.sqrt 2, Real.pi / Real.sqrt 2],
    by simp, by simpa using sq_pi_div_sqrt_two_add, by rw [ninePointPhase_axis]; linarith⟩,
    3 / 190, by norm_num, fun h t hh ht hρ => ?_⟩
  · -- the expansion: the remainder is `-ρ⁴/(Φ(ρ² + Φ))`
    refine IsBigO.of_bound (1 / ninePointPhase θ ^ 2) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    have hρ0 : 0 < ρ := hρ
    rw [ninePointSymbol_smul_inv hh.ne']
    generalize ninePointPhase θ = P at hθ ⊢
    have hρP : ρ ^ 2 + P ≠ 0 := by positivity
    have e : (1 + (h / ρ) ^ 2 * ((h ^ 2)⁻¹ * P))⁻¹ - ρ ^ 2 / P =
        -(ρ ^ 4 / (P * (ρ ^ 2 + P))) := by
      field_simp
      ring
    rw [e, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity), div_mul_eq_mul_div, one_mul]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hθ.le
  · -- the bound at `ω = θ/h`, `ω' = θ'/h`
    refine ⟨h⁻¹ • ![Real.pi, 0], h⁻¹ • ![Real.pi / Real.sqrt 2, Real.pi / Real.sqrt 2], ?_, ?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    · simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      calc (h⁻¹ * (Real.pi / Real.sqrt 2)) ^ 2 + (h⁻¹ * (Real.pi / Real.sqrt 2)) ^ 2
          = h⁻¹ ^ 2 * ((Real.pi / Real.sqrt 2) ^ 2 + (Real.pi / Real.sqrt 2) ^ 2) := by ring
        _ = h⁻¹ ^ 2 * Real.pi ^ 2 := by rw [sq_pi_div_sqrt_two_add]
        _ = (Real.pi / h) ^ 2 := by ring
    · rw [ninePointSymbol_smul_inv hh.ne', ninePointSymbol_smul_inv hh.ne', ninePointPhase_axis]
      set P := ninePointPhase ![Real.pi / Real.sqrt 2, Real.pi / Real.sqrt 2]
      set x := (h / t) ^ 2 with hx
      have hx0 : 0 < x := by positivity
      have hx1 : x ≤ 1 := by
        rw [hx]
        exact pow_le_one₀ (by positivity) hρ
      have e1 : (1 + t ^ 2 * ((h ^ 2)⁻¹ * 4))⁻¹ = x / (x + 4) := by
        rw [hx]
        field_simp
      have e2 : (1 + t ^ 2 * ((h ^ 2)⁻¹ * P))⁻¹ = x / (x + P) := by
        rw [hx]
        field_simp
      rw [e1, e2]
      have hP0 : 0 < P := by linarith
      have hdiff : x / (x + 4) - x / (x + P) = x * (P - 4) / ((x + 4) * (x + P)) := by
        field_simp
        ring
      have hpos : 0 ≤ x / (x + 4) - x / (x + P) := by
        rw [hdiff]
        exact div_nonneg (mul_nonneg hx0.le (by linarith)) (by positivity)
      rw [abs_of_nonneg hpos, hdiff, le_div_iff₀ (by positivity)]
      have h1 : (x + 4) * (x + P) ≤ 95 / 3 := by nlinarith
      nlinarith

end Pyramids
