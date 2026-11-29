/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Price
import Pyramids.SubsamplingLine

/-!
# `prop:helmholtz-subsampling` read in sense (ii) of `def:exact-senses`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:helmholtz-subsampling`, and
`def:exact-senses`. Fidelity review, rows R1 and R39: the proposition's notion of an exact
subsample, `IsExactSubsample`, is sense (ii), `IsExactSubsampleIn`, for the grid family of the
five-point Laplacian on the coarse grid, `stencilFamily (gridLap (q h))`. The mass the subsample
keeps is the constant `C`, the coarse member having mass one; conversely the member of
`stencilFamily` is the coarse kernel `Λ^{(qh,γ')}_{t'}`, by the uniqueness of the summable
resolvent (`discrete_helmholtz_kernel`).
-/

namespace Pyramids

open AffineHemigroup

variable {d : ℕ}

/-- **The two readings of an exact subsample agree.** For `d ≥ 1`, `h > 0`, an integer `q ≥ 2`,
`t > 0` and `γ`, the subsample of `Λ^{(h,γ)}_t` is exact (`IsExactSubsample`) if and only if it is
exact in sense (ii) into the grid family of `Δ_{qh}` (`IsExactSubsampleIn`). -/
theorem isExactSubsample_iff_isExactSubsampleIn (hd : 1 ≤ d) {h : ℝ} (hh : 0 < h) {q : ℕ}
    (hq : 2 ≤ q) {t : ℝ} (γ : ℕ) :
    IsExactSubsample d h q t γ ↔
      IsExactSubsampleIn (stencilFamily (gridLap ((q : ℝ) * h))) q (helmKernel d h t γ) := by
  have hqh : 0 < (q : ℝ) * h := mul_pos (by exact_mod_cast (by omega : 0 < q)) hh
  constructor
  · rintro ⟨C, hC, t', ht', γ', hγ', hex⟩
    have hK := isProbKernel_kpow (isProbKernel_discreteHelmholtz hd hqh ht') γ'
    have hsum : ∑' m : Zd d, helmKernel d h t γ ((q : ℤ) • m) = C := by
      simp_rw [hex]
      rw [tsum_mul_left, helmKernel, hK.2.2, mul_one]
    refine ⟨hq, by rw [hsum]; exact hC, t', ht', γ', hγ', discreteHelmholtz d ((q : ℝ) * h) t',
      ⟨(isProbKernel_discreteHelmholtz hd hqh ht').2.1, discreteHelmholtz_eqn hd hqh ht'⟩, ?_⟩
    funext m
    rw [hsum, hex, ← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul, helmKernel]
  · rintro ⟨-, hpos, t', ht', γ', hγ', κ, ⟨hκs, hκe⟩, hmem⟩
    have hκ : κ = discreteHelmholtz d ((q : ℝ) * h) t' :=
      (discrete_helmholtz_kernel hd hqh ht').2.2.2.2 κ (bounded_of_summable_Z hκs) hκe
    set C := ∑' m : Zd d, helmKernel d h t γ ((q : ℤ) • m) with hC
    refine ⟨C, hpos, t', ht', γ', hγ', fun m => ?_⟩
    have h1 : C⁻¹ * helmKernel d h t γ ((q : ℤ) • m) = kpow κ γ' m := congrFun hmem m
    have h2 : helmKernel d ((q : ℝ) * h) t' γ' m = kpow κ γ' m := by rw [hκ, helmKernel]
    rw [h2, ← h1, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- **`prop:helmholtz-subsampling`(1) in the proposition's own words**: on the line, at index `1`,
the subsample is exact, `IsExactSubsample 1 h q t 1`, for `h > 0`, `q ≥ 2`, `t > 0`. -/
theorem isExactSubsample_line_index_one {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {t : ℝ}
    (ht : 0 < t) : IsExactSubsample 1 h q t 1 := by
  obtain ⟨-, -, -, -, -, t', ht', -, -, C, hC, hex⟩ := subsampling_line_index_one hh hq ht
  refine ⟨C, hC, t', ht', 1, le_rfl, fun m => ?_⟩
  have hm : m = fun _ => m 0 := funext fun i => by rw [Subsingleton.elim i 0]
  have hqm : (q : ℤ) • m = fun _ => (q : ℤ) * m 0 := funext fun i => by
    rw [Pi.smul_apply, smul_eq_mul, Subsingleton.elim i 0]
  have h1 := hex (m 0)
  rw [lineHelmKernel, lineHelmKernel] at h1
  rw [hqm, h1, ← hm]

end Pyramids
