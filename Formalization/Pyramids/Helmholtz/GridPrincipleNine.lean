/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.NinePointFamily
import Pyramids.Helmholtz.GridPrincipleFive

/-!
# `prop:grid-implicit-euler-principle-nine`: the nine-point kernel has the principle on `𝒩_8`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:grid-implicit-euler-principle-nine`.
Phase 5, wave 1g.

The operator `1 - t²Δ_9` is the convolution with the finitely supported kernel
`k_9 = (1 + a)δ₀ - aσ_9`, `a = (10/3)ν_h` (`ninePointOpKernel`), for every input, and
`κ^9_t * k_9 = δ₀` by `prop:nine-point-family`(1). `κ^9_t` is symmetric by its invariance under
`n ↦ -n`. As `σ_9` has mass one on `𝒩_8`, `k_9 * u = u - Lu` with
`Lu(x) = ∑_{n ∈ 𝒩_8} aσ_9(n)(u(x+n) - u(x))`, whose weights are `(2/3)ν_h` on `𝒩_4` and `(1/6)ν_h`
on the diagonals. The "if" direction of `prop:grid-implicit-euler-principle` gives the principle.
-/

namespace Pyramids

open AffineHemigroup

/-- `𝒩_8` as a `Finset`. -/
def nbrs8F : Finset (Zd 2) :=
  {zbasis 0, -zbasis 0, zbasis 1, -zbasis 1, zbasis 0 + zbasis 1, zbasis 0 - zbasis 1,
    -zbasis 0 + zbasis 1, -zbasis 0 - zbasis 1}

theorem coe_nbrs8F : ((nbrs8F : Finset (Zd 2)) : Set (Zd 2)) = nbrs8 := by
  ext n
  simp only [nbrs8F, nbrs8, diagNbrs, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, Set.mem_union, axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_two]
  tauto

theorem zero_not_mem_nbrs8F : (0 : Zd 2) ∉ nbrs8F := by
  simp only [nbrs8F, Finset.mem_insert, Finset.mem_singleton, zd2_eq_iff, Pi.neg_apply,
    Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  omega

theorem neg_mem_nbrs8F : ∀ n ∈ nbrs8F, -n ∈ nbrs8F := by
  intro n hn
  simp only [nbrs8F, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp only [zd2_eq_iff, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01,
    zbasis10, zbasis11, neg_neg, neg_zero]
  all_goals decide

/-- The kernel `k_9 = (1 + a)δ₀ - aσ_9` of `1 - t²Δ_9`, convolved with any `u`. -/
theorem hasSum_ninePointOp_mul (a : ℝ) (u : Zd 2 → ℝ) (n : Zd 2) :
    HasSum (fun m => ((1 + a) * deltaZ m - a * ninePointStep m) * u (n - m))
      ((1 + a) * u n - a * kconv u ninePointStep n) := by
  have H := (hasSum_delta_mul 0 n u (1 + a)).sub ((hasSum_ninePointStep_mul u n).mul_left a)
  rw [kconv_ninePointStep]
  rw [sub_zero] at H
  have e : (fun m => ((1 + a) * deltaZ m - a * ninePointStep m) * u (n - m)) =
      fun b => (1 + a) * deltaZ (b - 0) * u (n - b) - a * (ninePointStep b * u (n - b)) := by
    funext m
    rw [sub_zero]
    ring
  rw [e]
  exact H

/-- **The kernel `k_9 = (1 + a)δ₀ - aσ_9` of `1 - t²Δ_9`**, `a = (10/3)ν_h`. -/
noncomputable def ninePointOpKernel (h t : ℝ) (m : Zd 2) : ℝ :=
  (1 + 10 / 3 * (t ^ 2 / h ^ 2)) * deltaZ m - 10 / 3 * (t ^ 2 / h ^ 2) * ninePointStep m

theorem summable_ninePointOpKernel (h t : ℝ) : Summable (ninePointOpKernel h t) := by
  have := (hasSum_ninePointOp_mul (10 / 3 * (t ^ 2 / h ^ 2)) (fun _ => 1) 0).summable
  simp only [mul_one] at this
  exact this

section OpKernel

variable {h : ℝ} (hh : 0 < h)
include hh

/-- `k_9 * u = u - t²Δ_9u`, for every `u`. -/
theorem kconv_ninePointOpKernel (t : ℝ) (u : Zd 2 → ℝ) (n : Zd 2) :
    kconv (ninePointOpKernel h t) u n = u n - t ^ 2 * ninePointLap h u n := by
  rw [ninePoint_op_eq hh]
  exact (hasSum_ninePointOp_mul _ u n).tsum_eq

/-- `κ^9_t * k_9 = δ₀`. -/
theorem kconv_ninePointHelmholtz_opKernel {t : ℝ} (ht : 0 < t) :
    kconv (ninePointHelmholtz h t) (ninePointOpKernel h t) = deltaZ := by
  funext n
  rw [kconv_comm, kconv_ninePointOpKernel hh, ninePointHelmholtz_eqn hh ht n]

end OpKernel

/-- `κ^9_t` is symmetric. -/
theorem ninePointHelmholtz_neg (h t : ℝ) (n : Zd 2) :
    ninePointHelmholtz h t (-n) = ninePointHelmholtz h t n := by
  have hε : ∀ i : Fin 2, (fun _ => (-1 : ℤ)) i = 1 ∨ (fun _ => (-1 : ℤ)) i = -1 :=
    fun _ => Or.inr rfl
  have := ninePointHelmholtz_invariant (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) hε h t n
  rwa [show gmap (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) n = -n by
    funext i; simp [gmap]] at this

/-- **`prop:grid-implicit-euler-principle-nine`.** For every `h, t > 0` the nine-point kernel
`κ^9_t` has the principle on `𝒩_8`. -/
theorem grid_implicit_euler_principle_nine {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    HasGridImplicitEulerPrinciple nbrs8 (ninePointHelmholtz h t) := by
  set a := 10 / 3 * (t ^ 2 / h ^ 2) with ha
  have ha0 : 0 < a := by positivity
  have hK := isProbKernel_ninePointHelmholtz hh ht
  have hκ : IsSignedKernel (ninePointHelmholtz h t) :=
    ⟨ninePointHelmholtz_neg h t, hK.2.1, hK.2.2⟩
  rw [← coe_nbrs8F]
  refine (grid_implicit_euler_principle (d := 2) nbrs8F zero_not_mem_nbrs8F
    neg_mem_nbrs8F _ _ hκ (summable_ninePointOpKernel h t)
    (kconv_ninePointHelmholtz_opKernel hh ht)).2
    ⟨fun n => a * ninePointStep n, fun n _ => mul_nonneg ha0.le (isProbKernel_ninePointStep.1 n),
      fun u _ x => ?_⟩
  rw [kconv_ninePointOpKernel hh, ninePoint_op_eq hh, kconv_ninePointStep]
  simp only [nbrs8F]
  rw [Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_insert (by simp [zd2_eq_iff]),
    Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_insert (by simp [zd2_eq_iff]),
    Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_insert (by simp [zd2_eq_iff]),
    Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_singleton]
  simp only [ninePointStep_coord, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01,
    zbasis10, zbasis11, nineCoord]
  norm_num
  have e1 : x + -zbasis 0 = x - zbasis 0 := by abel
  have e2 : x + -zbasis 1 = x - zbasis 1 := by abel
  have e3 : x + (zbasis 0 + zbasis 1) = x + zbasis 0 + zbasis 1 := by abel
  have e4 : x + (zbasis 0 - zbasis 1) = x + zbasis 0 - zbasis 1 := by abel
  have e5 : x + (-zbasis 0 + zbasis 1) = x - zbasis 0 + zbasis 1 := by abel
  have e6 : x + (-zbasis 0 - zbasis 1) = x - zbasis 0 - zbasis 1 := by abel
  rw [e1, e2, e3, e4, e5, e6]
  rw [ha]
  ring

end Pyramids
