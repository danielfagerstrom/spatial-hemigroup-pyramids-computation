/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.MaternHessian
import Pyramids.MaternRiesz
import Pyramids.Defs.Jet

/-!
# `cor:hessian-from-level-difference`: the Hessian of a level from its level difference

Blueprint: `blueprint/src/parts/08-jet.tex`, `cor:hessian-from-level-difference`. Phase 5, wave 1d.

The corollary is the three clauses of `prop:matern-hessian` and `prop:matern-hessian-riesz` at the
range `ct` in place of `t`, with `f := u₀`, so that `u = u₁` and `f - u = b`:

* the gradient and its `L¹` bound are `matern_hessian_gradient`;
* `u₁ ∈ H²`, the Riesz identity and the trace are `matern_hessian_riesz`, the trace rewritten from
  `(ct)⁻²(u₁ - u₀)` to `-(ct)⁻²b`;
* the traceless identity is the first clause of `matern_hessian_traceless`, at the same `L²`
  witness `hu`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory

variable {d : ℕ}

/-- **`cor:hessian-from-level-difference`**: for `u₀ ∈ L²(ℝ^d)`, `u₁ := G_{ct} * u₀` and
`b := u₀ - u₁`, `u₁ ∈ H²`, `∂ₖu₁ = (∂ₖG_{ct}) * u₀` with `‖∂ₖG_{ct}‖₁ ≤ (ct)⁻¹`,
`Δu₁ = -(ct)^{-2}b`, `∂ᵢ∂ⱼu₁ = (ct)^{-2}R_iR_jb` and
`∂ᵢ∂ⱼu₁ - (δᵢⱼ/d)Δu₁ = (ct)^{-2}(R_iR_j + δᵢⱼ/d)b`. -/
theorem hessian_from_level_difference (hd : 1 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (G : Rd d → ℝ) (hGi : Integrable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGhat : ∀ ω : Rd d,
      fourierPlus (fun x => (G x : ℂ)) ω = (((1 + (c * t) ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (u₀ : L2C d) :
    ∃ hu : MemLp (gconvC G u₀) 2 volume,
      IsH2 (gconvC G u₀) ∧
      (∀ k : Fin d, ∃ H : Rd d → ℝ, Integrable H ∧ ∫ x, |H x| ≤ 1 / (c * t) ∧
        IsWeakPartial k (fun x => (G x : ℂ)) (fun x => (H x : ℂ)) ∧
        IsWeakPartial k (gconvC G u₀) (gconvC H u₀)) ∧
      (∀ v : Fin d → L2C d, (∀ i, IsWeakPartial2 i i (gconvC G u₀) (v i)) →
        ∀ᵐ x ∂volume, ∑ i, (v i : Rd d → ℂ) x =
          -(((c * t) ^ 2)⁻¹ : ℂ) * ((u₀ : Rd d → ℂ) x - gconvC G u₀ x)) ∧
      (∀ (i j : Fin d) (v : L2C d), IsWeakPartial2 i j (gconvC G u₀) v →
        IsL2Multiplier (rieszSymbol i j) (u₀ - hu.toLp (gconvC G u₀))
          ((((c * t) ^ 2 : ℝ) : ℂ) • v)) ∧
      ∀ v : Fin d → Fin d → L2C d, (∀ i j, IsWeakPartial2 i j (gconvC G u₀) (v i j)) →
        ∀ i j, IsL2Multiplier (fun ω => rieszSymbol i j ω + if i = j then ((d : ℂ))⁻¹ else 0)
          (u₀ - hu.toLp (gconvC G u₀))
          ((((c * t) ^ 2 : ℝ) : ℂ) •
            (v i j - (if i = j then ((d : ℂ))⁻¹ else 0) • ∑ k, v k k)) := by
  have hct : 0 < c * t := mul_pos hc ht
  obtain ⟨hu, hH2, hR, hΔ⟩ := matern_hessian_riesz hct G hGi hGhat u₀
  refine ⟨hu, hH2, fun k => ?_, fun v hv => ?_, hR, fun v hv i j => ?_⟩
  · obtain ⟨H, hHi, hHb, hHG, hHf⟩ := matern_hessian_gradient hct G hGi hG0 hGhat k
    exact ⟨H, hHi, hHb, hHG, hHf u₀⟩
  · filter_upwards [hΔ v hv] with x hx
    rw [hx]
    push_cast
    ring
  · exact (matern_hessian_traceless hd hct G hGi hGhat).1 u₀ hu v hv i j

end Pyramids
