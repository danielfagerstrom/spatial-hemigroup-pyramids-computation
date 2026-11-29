/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.FullMehrstellenCascade
import Pyramids.Helmholtz.GridPrinciple

/-!
# `prop:full-mehrstellen-no-principle`: the Mehrstellen kernel has no principle

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:full-mehrstellen-no-principle`. Wave 2d:
the declaration moved here from `PyramidsSkeleton.Ch05Helmholtz`, its statement unchanged.

## The route

The printed one.

* **The inverse.** `k^M := δ₀ + ν_h c`, with `c` the coefficient kernel of `Φ^*`
  (`mehrstellenCoeffKernel`), has the transform `1 + ν_hΦ^*(θ) = 1 + t²D^*(θ/h)`, so
  `κ^M_t * k^M = δ₀`: the transforms multiply to `1`, and a summable kernel on `ℤ²` is determined by
  its Fourier series (`eq_of_gridFourier_eq`).
* **The principle forces `k^M(n) ≤ 0` off the origin.** By `prop:grid-implicit-euler-principle`
  the principle gives `k^M * u = u - Lu` for bounded `u`, with `r ≥ 0`; at `u = 1_{-n}`, `n ≠ 0`,
  and the origin this reads `k^M(n) = -∑_m r_m 1_{-n}(m) ≤ 0`.
* **But `k^M(1,1) = ν_h c_{(1,1)} > 0`** (`prop:full-mehrstellen`(3)).
-/

set_option linter.unusedSectionVars false

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter Complex
open scoped Topology

/-- **The inverse of `κ^M_t`**: `δ₀ + ν_h c` is a summable convolution inverse. -/
theorem kconv_mehrstellenKernel_inverse {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    kconv (mehrstellenKernel h t)
      (fun n => 1 * deltaZ n + t ^ 2 / h ^ 2 * mehrstellenCoeffKernel n) = deltaZ := by
  have hK := summable_mehrstellenKernel hh ht
  have hk : Summable (fun n => 1 * deltaZ n + t ^ 2 / h ^ 2 * mehrstellenCoeffKernel n) :=
    (summable_deltaZ.mul_left _).add (summable_mehrstellenCoeffKernel.mul_left _)
  refine eq_of_gridFourier_eq (summable_kconv hK hk) summable_deltaZ fun θ => ?_
  set ω := h⁻¹ • θ with hω
  have hθ : θ = h • ω := by rw [hω, smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  have hΦ : mehrstellenPhase θ = h ^ 2 * mehrstellenSymbol h ω := (full_mehrstellen_3).1 h hh θ
  rw [gridFourier_kconv hK hk, gridFourier_add_smul summable_deltaZ
    summable_mehrstellenCoeffKernel, gridFourier_deltaZ, gridFourier_mehrstellenCoeffKernel, hΦ]
  rw [hθ, (full_mehrstellen_1 hh ht).2.2.2.2.2.2.2.2.2.2 ω]
  have hD := mehrstellenSymbol_nonneg hh ω
  have h1 : (1 : ℝ) + t ^ 2 * mehrstellenSymbol h ω ≠ 0 := by positivity
  have hh2 : h ^ 2 ≠ 0 := by positivity
  have e : (1 : ℝ) * 1 + t ^ 2 / h ^ 2 * (h ^ 2 * mehrstellenSymbol h ω) =
      1 + t ^ 2 * mehrstellenSymbol h ω := by field_simp
  have e' : ((1 : ℝ) : ℂ) * 1 +
      ((t ^ 2 / h ^ 2 : ℝ) : ℂ) * ((h ^ 2 * mehrstellenSymbol h ω : ℝ) : ℂ)
      = ((1 + t ^ 2 * mehrstellenSymbol h ω : ℝ) : ℂ) := by
    rw [← e]; push_cast; ring
  rw [e', ← Complex.ofReal_mul, inv_mul_cancel₀ h1, Complex.ofReal_one]

/-- **`prop:full-mehrstellen-no-principle`.** For every `h, t > 0` and every finite symmetric
`𝒩 ⊂ ℤ² ∖ {0}`, `κ^M_t` does not have the signed principle on `𝒩`; for `t ≥ h/√8` it is a
(symmetric) probability without the principle on `𝒩`. -/
theorem full_mehrstellen_no_principle {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (N : Set (Zd 2))
    (hN : N.Finite) (hNsymm : ∀ n ∈ N, -n ∈ N) (h0 : (0 : Zd 2) ∉ N) :
    ¬ HasGridImplicitEulerPrinciple N (mehrstellenKernel h t) ∧
      (h / Real.sqrt 8 ≤ t → IsProbKernel (mehrstellenKernel h t) ∧
        (∀ n, mehrstellenKernel h t (-n) = mehrstellenKernel h t n) ∧
        ¬ HasGridImplicitEulerPrinciple N (mehrstellenKernel h t)) := by
  obtain ⟨-, -, -, -, -, -, hsum, hsum1, hinv, -, -⟩ := full_mehrstellen_1 hh ht
  -- the kernel is symmetric
  have hsymm : ∀ n, mehrstellenKernel h t (-n) = mehrstellenKernel h t n := by
    intro n
    have := hinv 1 (fun _ => -1) (fun _ => Or.inr rfl) n
    have e : (fun i => (-1 : ℤ) * n ((1 : Equiv.Perm (Fin 2)) i)) = -n := by
      funext i; simp
    rwa [e] at this
  have hsigned : IsSignedKernel (mehrstellenKernel h t) := ⟨hsymm, hsum, hsum1⟩
  set k : Zd 2 → ℝ := fun n => 1 * deltaZ n + t ^ 2 / h ^ 2 * mehrstellenCoeffKernel n with hkdef
  have hk : Summable k :=
    (summable_deltaZ.mul_left _).add (summable_mehrstellenCoeffKernel.mul_left _)
  have hinvk : kconv (mehrstellenKernel h t) k = deltaZ := kconv_mehrstellenKernel_inverse hh ht
  -- `k(1, 1) > 0`
  set n₀ : Zd 2 := ![1, 1] with hn₀
  have hn₀0 : n₀ ≠ 0 := by
    intro e
    have := congrFun e 0
    simp [hn₀] at this
  have hc : 0 < mehrstellenCoeffKernel n₀ := by
    obtain ⟨-, -, ⟨x, hx, hlo, -⟩, -⟩ := full_mehrstellen_3
    rw [mehrstellenCoeff_eq] at hx
    have hx' : mehrstellenCoeffKernel ![1, 1] = x := Complex.ofReal_injective hx
    rw [hn₀, hx']
    linarith
  have hkn₀ : 0 < k n₀ := by
    have hd : deltaZ n₀ = 0 := by simp [deltaZ, hn₀0]
    simp only [hkdef, hd, mul_zero, zero_add]
    positivity
  -- the principle fails
  have hno : ¬ HasGridImplicitEulerPrinciple N (mehrstellenKernel h t) := by
    intro hP
    have hNe : N = ((hN.toFinset : Finset (Zd 2)) : Set (Zd 2)) := by simp
    rw [hNe] at hP
    obtain ⟨r, hr, hrep⟩ := (grid_implicit_euler_principle (d := 2) hN.toFinset
      (by simpa using h0) (fun n hn => by simpa using hNsymm n (by simpa using hn))
      (mehrstellenKernel h t) k hsigned hk hinvk).1 hP
    set u : Zd 2 → ℝ := fun m => if m = -n₀ then 1 else 0 with hu
    have hub : ∃ C : ℝ, ∀ n, |u n| ≤ C := ⟨1, fun n => by simp only [hu]; split_ifs <;> simp⟩
    have h1 := hrep u hub 0
    have hl : kconv k u 0 = k n₀ := by
      unfold kconv
      rw [tsum_eq_single n₀]
      · simp [hu]
      · intro m hm
        have : ¬ (0 - m = -n₀) := by
          intro e; apply hm; rw [zero_sub, neg_inj] at e; exact e
        simp only [hu]
        rw [if_neg this, mul_zero]
    have hu0 : u 0 = 0 := by
      simp only [hu]
      rw [if_neg]
      intro e
      exact hn₀0 (neg_eq_zero.1 e.symm)
    rw [hl, hu0, zero_sub] at h1
    have hs : 0 ≤ ∑ n ∈ hN.toFinset, r n * (u (0 + n) - 0) := by
      refine Finset.sum_nonneg fun n hn => mul_nonneg (hr n hn) ?_
      simp only [hu, zero_add, sub_zero]
      split_ifs <;> norm_num
    linarith
  refine ⟨hno, fun h8 => ⟨?_, hsymm, hno⟩⟩
  exact (positivity_threshold hh ht).1.2 ((threshold_iff hh ht).1 h8)

end Pyramids
