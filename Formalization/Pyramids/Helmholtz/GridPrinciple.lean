/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.DiscreteHelmholtz
import Pyramids.Defs.Helmholtz
import Pyramids.Line.KconvBdd

/-!
# `prop:grid-implicit-euler-principle`: the signed principle as a characterization

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:grid-implicit-euler-principle`. Phase 5,
wave 1a.

Convolution by a summable kernel is associative against a bounded third argument, so for a kernel
`κ` with summable inverse `k` the bounded inputs and outputs of `κ *` correspond through `k *`.
The "if" direction reads the sign of `Lu` at an `𝒩`-extremum. The "only if" direction tests the
principle at the origin with the bounded functions `±1_{-n}`: `k` vanishes off `𝒩 ∪ {0}` and is
nonpositive on `𝒩`; the mass of `k` is `1`, by summing `κ * k = δ₀` (the sum of a convolution is
the product of the sums), which fixes `k(0)`.
-/

namespace Pyramids

open AffineHemigroup

variable {d : ℕ}

/-- **`prop:grid-implicit-euler-principle`.** On `ℤ^d`, `d ≥ 1`, for a finite symmetric
`𝒩 ⊂ ℤ^d ∖ {0}` and a real symmetric summable kernel `κ` of mass one with a summable convolution
inverse `k` (`κ * k = δ₀`): `κ` has the signed principle on `𝒩` iff `k * u = u - Lu` for every
bounded `u`, with `Lu(x) = ∑_{n ∈ 𝒩} r_n(u(x+n) - u(x))` and all `r_n ≥ 0`. -/
theorem grid_implicit_euler_principle {d : ℕ} (N : Finset (Zd d))
    (h0 : (0 : Zd d) ∉ N) (hNsymm : ∀ n ∈ N, -n ∈ N) (κ k : Zd d → ℝ) (hκ : IsSignedKernel κ)
    (hk : Summable k) (hinv : kconv κ k = deltaZ) :
    HasGridImplicitEulerPrinciple (N : Set (Zd d)) κ ↔
      ∃ r : Zd d → ℝ, (∀ n ∈ N, 0 ≤ r n) ∧ ∀ u : Zd d → ℝ, (∃ C : ℝ, ∀ n, |u n| ≤ C) →
        ∀ x : Zd d, kconv k u x = u x - ∑ n ∈ N, r n * (u (x + n) - u x) := by
  obtain ⟨-, hκs, hκ1⟩ := hκ
  have hinv' : kconv k κ = deltaZ := by rw [kconv_comm, hinv]
  -- `k * (κ * f) = f` and `κ * (k * u) = u` for bounded `f`, `u`.
  have hkκ : ∀ f : Zd d → ℝ, (∃ C, ∀ n, |f n| ≤ C) → kconv k (kconv κ f) = f := fun f hf => by
    rw [← kconv_assoc_bdd hk hκs hf, hinv', kconv_deltaZ_left]
  have hκk : ∀ u : Zd d → ℝ, (∃ C, ∀ n, |u n| ≤ C) → kconv κ (kconv k u) = u := fun u hu => by
    rw [← kconv_assoc_bdd hκs hk hu, hinv, kconv_deltaZ_left]
  constructor
  · intro hP
    -- the principle at the origin, for the input `k * u`
    have test : ∀ u : Zd d → ℝ, (∃ C, ∀ n, |u n| ≤ C) → (∀ y ∈ N, u y ≤ u 0) →
        u 0 ≤ ∑' m, k m * u (-m) := by
      intro u hu hmax
      have h := (hP (kconv k u) (kconv_bdd hk hu) 0).1
      rw [hκk u hu] at h
      have h' := h (fun y hy => by rw [zero_add]; exact hmax y (Finset.mem_coe.1 hy))
      simpa [kconv] using h'
    -- the value of `∑ k(m) u(-m)` for `u = c 1_{-n}`
    have hsum_ind : ∀ (n : Zd d) (c : ℝ),
        ∑' m, k m * (if m = n then c else 0) = k n * c := by
      intro n c
      rw [tsum_eq_single n (fun m hm => by simp [hm])]
      simp
    have hind : ∀ (n : Zd d) (c : ℝ),
        (fun m => k m * (fun y => if y = -n then c else 0) (-m)) =
          fun m => k m * (if m = n then c else 0) := by
      intro n c
      funext m
      simp only [neg_inj]
    have hbdd_ind : ∀ (n : Zd d) (c : ℝ),
        ∃ C, ∀ y, |(fun y : Zd d => if y = -n then c else 0) y| ≤ C :=
      fun n c => ⟨|c|, fun y => by dsimp only; split_ifs <;> simp⟩
    -- `k` vanishes off `𝒩 ∪ {0}`
    have hoff : ∀ n, n ∉ N → n ≠ 0 → k n = 0 := by
      intro n hnN hn0
      have hnegN : -n ∉ N := fun h => hnN (by simpa using hNsymm _ h)
      have hneg0 : (0 : Zd d) ≠ -n := fun h => hn0 (by simpa using h.symm)
      have hmax : ∀ c : ℝ, ∀ y ∈ N, (fun y : Zd d => if y = -n then c else 0) y ≤
          (fun y : Zd d => if y = -n then c else 0) 0 := by
        intro c y hy
        have hy' : y ≠ -n := fun h => hnegN (h ▸ hy)
        simp [hy', hneg0]
      have h1 := test _ (hbdd_ind n 1) (hmax 1)
      have h2 := test _ (hbdd_ind n (-1)) (hmax (-1))
      rw [hind, hsum_ind] at h1 h2
      simp only [hneg0, if_false] at h1 h2
      linarith
    -- `k` is nonpositive on `-𝒩 = 𝒩`
    have hneg : ∀ n, -n ∈ N → k n ≤ 0 := by
      intro n hn
      have hneg0 : (0 : Zd d) ≠ -n := fun h => h0 (h ▸ hn)
      have hmax : ∀ y ∈ N, (fun y : Zd d => if y = -n then (-1 : ℝ) else 0) y ≤
          (fun y : Zd d => if y = -n then (-1 : ℝ) else 0) 0 := by
        intro y _
        simp only [hneg0, if_false]
        split_ifs <;> norm_num
      have h1 := test _ (hbdd_ind n (-1)) hmax
      rw [hind, hsum_ind] at h1
      simp only [hneg0, if_false] at h1
      linarith
    -- the mass of `k`
    have hmass : ∑' m, k m = 1 := by
      have := tsum_kconv hκs hk
      rw [hinv, tsum_deltaZ, hκ1, one_mul] at this
      exact this.symm
    have hsupp : ∀ m ∉ insert 0 N, k m = 0 := fun m hm => by
      rw [Finset.mem_insert, not_or] at hm
      exact hoff m hm.2 hm.1
    have hmass' : k 0 + ∑ m ∈ N, k m = 1 := by
      rw [← hmass, tsum_eq_sum hsupp, Finset.sum_insert h0]
    have hreflect : ∀ f : Zd d → ℝ, ∑ m ∈ N, f m = ∑ n ∈ N, f (-n) := fun f =>
      Finset.sum_nbij' (fun n => -n) (fun n => -n) (fun n hn => hNsymm n hn)
        (fun n hn => hNsymm n hn) (fun n _ => neg_neg n) (fun n _ => neg_neg n)
        (fun n _ => by rw [neg_neg])
    refine ⟨fun n => -k (-n), fun n hn => by
      have := hneg (-n) (by rw [neg_neg]; exact hn); linarith, fun u _ x => ?_⟩
    have hterm : ∀ m ∉ insert 0 N, k m * u (x - m) = 0 := fun m hm => by
      rw [hsupp m hm, zero_mul]
    unfold kconv
    rw [tsum_eq_sum hterm, Finset.sum_insert h0, sub_zero, hreflect]
    have hk0 : k 0 = 1 - ∑ n ∈ N, k (-n) := by rw [← hreflect]; linarith
    beta_reduce
    have e1 : ∑ n ∈ N, k (-n) * u (x - -n) = ∑ n ∈ N, k (-n) * u (x + n) :=
      Finset.sum_congr rfl fun n _ => by rw [sub_neg_eq_add]
    have e2 : ∑ n ∈ N, -k (-n) * (u (x + n) - u x) =
        u x * ∑ n ∈ N, k (-n) - ∑ n ∈ N, k (-n) * u (x + n) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n _ => by ring
    rw [e1, e2, hk0]
    ring
  · rintro ⟨r, hr, hL⟩ f hf x
    set u := kconv κ f with hu_def
    have hu : ∃ C, ∀ n, |u n| ≤ C := kconv_bdd hκs hf
    have hfx : f x = u x - ∑ n ∈ N, r n * (u (x + n) - u x) := by
      rw [← hL u hu x, hu_def, hkκ f hf]
    constructor
    · intro hmax
      have : ∑ n ∈ N, r n * (u (x + n) - u x) ≤ 0 := Finset.sum_nonpos fun n hn =>
        mul_nonpos_of_nonneg_of_nonpos (hr n hn)
          (by have := hmax n (Finset.mem_coe.2 hn); linarith)
      linarith
    · intro hmin
      have : 0 ≤ ∑ n ∈ N, r n * (u (x + n) - u x) := Finset.sum_nonneg fun n hn =>
        mul_nonneg (hr n hn) (by have := hmin n (Finset.mem_coe.2 hn); dsimp only at this; linarith)
      linarith

end Pyramids
