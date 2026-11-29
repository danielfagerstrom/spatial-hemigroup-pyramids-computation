/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.GridPrinciple
import Pyramids.Helmholtz.MehrstellenSplitting

/-!
# `prop:grid-implicit-euler-principle-five`: the five-point kernel has the principle

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:grid-implicit-euler-principle-five`.
Phase 5, wave 1e.

The five-point kernel `κ_t` at `d = 2` is a probability kernel, symmetric by its invariance under
`n ↦ -n`. The operator `1 - t²Δ_h` is the convolution with the five-point kernel
`k_5 = (1 + 4ν_h)δ₀ - ν_h ∑_{n ∈ 𝒩_4} δ_n`, so `κ_t * k_5 = δ₀` by `prop:discrete-helmholtz`(1),
and `k_5 * u = u - Lu` with `Lu(x) = ν_h ∑_{n ∈ 𝒩_4}(u(x+n) - u(x))`. The "if" direction of
`prop:grid-implicit-euler-principle` gives the principle on `𝒩_4`; an `𝒩_8`-extremum is an
`𝒩_4`-extremum, which gives it on `𝒩_8`.
-/

namespace Pyramids

open AffineHemigroup

/-- `𝒩_4 = {±e₁, ±e₂}` as a `Finset`. -/
def nbrs4 : Finset (Zd 2) := {zbasis 0, -zbasis 0, zbasis 1, -zbasis 1}

theorem coe_nbrs4 : ((nbrs4 : Finset (Zd 2)) : Set (Zd 2)) = axisNbrs 2 := by
  ext n
  simp only [nbrs4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_two]
  tauto

theorem zero_not_mem_nbrs4 : (0 : Zd 2) ∉ nbrs4 := by
  simp only [nbrs4, Finset.mem_insert, Finset.mem_singleton, zd2_eq_iff, Pi.neg_apply,
    Pi.zero_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  omega

theorem neg_mem_nbrs4 : ∀ n ∈ nbrs4, -n ∈ nbrs4 := by
  intro n hn
  simp only [nbrs4, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl <;> simp

/-- **The principle passes to a larger neighbourhood.** -/
theorem HasGridImplicitEulerPrinciple.mono {d : ℕ} {N N' : Set (Zd d)} (hNN' : N ⊆ N')
    {κ : Zd d → ℝ} (hP : HasGridImplicitEulerPrinciple N κ) :
    HasGridImplicitEulerPrinciple N' κ := fun f hf x =>
  ⟨fun hmax => (hP f hf x).1 fun y hy => hmax y (hNN' hy),
    fun hmin => (hP f hf x).2 fun y hy => hmin y (hNN' hy)⟩

/-- The five-point kernel `k_5`, convolved with any `u`. -/
theorem hasSum_fivePoint_mul (ν : ℝ) (u : Zd 2 → ℝ) (n : Zd 2) :
    HasSum (fun m => ((1 + 4 * ν) * deltaZ (m - 0) + -ν * deltaZ (m - zbasis 0) +
        -ν * deltaZ (m - -zbasis 0) + -ν * deltaZ (m - zbasis 1) + -ν * deltaZ (m - -zbasis 1)) *
        u (n - m))
      ((1 + 4 * ν) * u n - ν * (u (n + zbasis 0) + u (n - zbasis 0) + u (n + zbasis 1) +
        u (n - zbasis 1))) := by
  have H := ((((hasSum_delta_mul 0 n u (1 + 4 * ν)).add
    (hasSum_delta_mul (zbasis 0) n u (-ν))).add (hasSum_delta_mul (-zbasis 0) n u (-ν))).add
    (hasSum_delta_mul (zbasis 1) n u (-ν))).add (hasSum_delta_mul (-zbasis 1) n u (-ν))
  convert H using 1
  · funext m
    ring
  · rw [sub_zero, sub_neg_eq_add, sub_neg_eq_add]
    ring

/-- **`prop:grid-implicit-euler-principle-five`.** For every `h, t > 0` the five-point kernel
`κ_t` at `d = 2` has the principle on `𝒩_4`, and hence on `𝒩_8`. -/
theorem grid_implicit_euler_principle_five {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    HasGridImplicitEulerPrinciple (axisNbrs 2) (discreteHelmholtz 2 h t) ∧
      HasGridImplicitEulerPrinciple nbrs8 (discreteHelmholtz 2 h t) := by
  set ν := t ^ 2 / h ^ 2 with hν
  have hν0 : 0 < ν := by positivity
  set k5 : Zd 2 → ℝ := fun m => (1 + 4 * ν) * deltaZ (m - 0) + -ν * deltaZ (m - zbasis 0) +
    -ν * deltaZ (m - -zbasis 0) + -ν * deltaZ (m - zbasis 1) + -ν * deltaZ (m - -zbasis 1)
    with hk5
  have hK := isProbKernel_discreteHelmholtz (d := 2) (by norm_num) hh ht
  -- `κ_t` is a real symmetric summable kernel of mass one
  have hsymm : ∀ n, discreteHelmholtz 2 h t (-n) = discreteHelmholtz 2 h t n := by
    intro n
    have hε : ∀ i : Fin 2, (fun _ => (-1 : ℤ)) i = 1 ∨ (fun _ => (-1 : ℤ)) i = -1 :=
      fun _ => Or.inr rfl
    have := kappa_invariant (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) hε h t n
    rwa [show gmap (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) n = -n by
      funext i; simp [gmap]] at this
  have hκ : IsSignedKernel (discreteHelmholtz 2 h t) := ⟨hsymm, hK.2.1, hK.2.2⟩
  -- `k_5` is summable
  have hk5s : Summable k5 := by
    have := (hasSum_fivePoint_mul ν (fun _ => 1) 0).summable
    simpa only [mul_one] using this
  -- `k_5 * u = (1 + 4ν)u - ν ∑_{𝒩_4} u(· + n)`, for every `u`
  have hk5u : ∀ (u : Zd 2 → ℝ) (n : Zd 2), kconv k5 u n =
      (1 + 4 * ν) * u n - ν * (u (n + zbasis 0) + u (n - zbasis 0) + u (n + zbasis 1) +
        u (n - zbasis 1)) := fun u n => (hasSum_fivePoint_mul ν u n).tsum_eq
  -- `κ_t * k_5 = δ₀`
  have hinv : kconv (discreteHelmholtz 2 h t) k5 = deltaZ := by
    funext n
    rw [kconv_comm, hk5u, ← discreteHelmholtz_eqn (d := 2) (by norm_num) hh ht n]
    simp only [gridLap, Fin.sum_univ_two]
    have hh2 : h ^ 2 ≠ 0 := by positivity
    rw [hν]
    field_simp
    ring
  have hP4 : HasGridImplicitEulerPrinciple (axisNbrs 2) (discreteHelmholtz 2 h t) := by
    rw [← coe_nbrs4]
    refine (grid_implicit_euler_principle (d := 2) nbrs4 zero_not_mem_nbrs4
      neg_mem_nbrs4 _ k5 hκ hk5s hinv).2 ⟨fun _ => ν, fun _ _ => hν0.le, fun u _ x => ?_⟩
    rw [hk5u]
    simp only [nbrs4]
    rw [Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_insert (by simp [zd2_eq_iff]),
      Finset.sum_insert (by simp [zd2_eq_iff]), Finset.sum_singleton]
    rw [← sub_eq_add_neg, ← sub_eq_add_neg]
    ring
  exact ⟨hP4, hP4.mono Set.subset_union_left⟩

end Pyramids
