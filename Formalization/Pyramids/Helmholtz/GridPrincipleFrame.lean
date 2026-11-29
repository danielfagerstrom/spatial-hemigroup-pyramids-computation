/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Price
import Pyramids.Line.ZConv
import Pyramids.Helmholtz.GridPrincipleNine
import Pyramids.Line.KconvBdd

/-!
# `prop:grid-implicit-euler-principle-frame`: the frame mask has no principle on `𝒩_8`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:grid-implicit-euler-principle-frame`.
Wave 3g: `grid_implicit_euler_principle_frame` moved here from `PyramidsSkeleton.Ch05Helmholtz`,
unchanged in name, binders and conclusion.

## The route

* **The inverse on the line.** With `ς := a/(1-a)²`, the sampled Laplace mask satisfies the
  three-point recursion `(1 + 2ς)λ(m) - ς(λ(m+1) + λ(m-1)) = δ₀(m)` (`geomKernel_rec`, the
  computation of `line_kappa_eq`), so `k_1 := (1 + 2ς)δ₀ - ς(δ₁ + δ₋₁)` is its convolution
  inverse; no Fourier series is needed.
* **The line** is the "if" direction of `prop:grid-implicit-euler-principle` at `d = 1` with
  `𝒩 = {±1}` and both weights `ς`.
* **The plane.** `k_1 ⊗ k_1`, nine point masses, is the inverse of `λ ⊗ λ`: its convolution with
  `λ ⊗ λ` at `n` is the product of the recursions at `n₁` and `n₂`. The witness
  `u = -1_{±e₁±e₂}` has the origin as an `𝒩_8`-maximum, `u = κ * f` for the bounded
  `f := (k_1 ⊗ k_1) * u`, and `f(0) = -4ς² < 0 = u(0)`. The characterization is not needed for
  this direction.
-/

namespace Pyramids

open AffineHemigroup

variable {a : ℝ}

/-! ## The line -/

/-- `{±1}` as a `Finset` of `ℤ¹`. -/
def nbrs1 : Finset (Zd 1) := {zbasis 0, -zbasis 0}

theorem coe_nbrs1 : ((nbrs1 : Finset (Zd 1)) : Set (Zd 1)) = axisNbrs 1 := by
  ext n
  simp only [nbrs1, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_one]

theorem zbasis_ne_neg_one : (zbasis 0 : Zd 1) ≠ -zbasis 0 := by
  intro h
  have := congrFun h 0
  simp [zbasis] at this

theorem zero_not_mem_nbrs1 : (0 : Zd 1) ∉ nbrs1 := by
  simp only [nbrs1, Finset.mem_insert, Finset.mem_singleton]
  rintro (h | h) <;> have := congrFun h 0 <;> simp [zbasis] at this

theorem neg_mem_nbrs1 : ∀ n ∈ nbrs1, -n ∈ nbrs1 := by
  intro n hn
  simp only [nbrs1, Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  rcases hn with rfl | rfl <;> simp

/-- The kernel `k_1 = (1 + 2ς)δ₀ - ς(δ₁ + δ₋₁)` on `ℤ¹`, convolved with any `u`. -/
theorem hasSum_lineInv_mul (s : ℝ) (u : Zd 1 → ℝ) (n : Zd 1) :
    HasSum (fun m => ((1 + 2 * s) * deltaZ (m - 0) + -s * deltaZ (m - zbasis 0) +
        -s * deltaZ (m - -zbasis 0)) * u (n - m))
      ((1 + 2 * s) * u (n - 0) + -s * u (n - zbasis 0) + -s * u (n - -zbasis 0)) := by
  have H := ((hasSum_delta_mul 0 n u (1 + 2 * s)).add (hasSum_delta_mul (zbasis 0) n u (-s))).add
    (hasSum_delta_mul (-zbasis 0) n u (-s))
  convert H using 1
  funext m
  ring

/-! ## The plane -/

/-- **`k_1 ⊗ k_1`**, the nine point masses of the inverse of the frame mask on `ℤ²`. -/
noncomputable def frameInvKernel (s : ℝ) (m : Zd 2) : ℝ :=
  (1 + 2 * s) ^ 2 * deltaZ (m - 0) + -(s * (1 + 2 * s)) * deltaZ (m - zbasis 0) +
    -(s * (1 + 2 * s)) * deltaZ (m - -zbasis 0) + -(s * (1 + 2 * s)) * deltaZ (m - zbasis 1) +
    -(s * (1 + 2 * s)) * deltaZ (m - -zbasis 1) + s ^ 2 * deltaZ (m - (zbasis 0 + zbasis 1)) +
    s ^ 2 * deltaZ (m - (zbasis 0 - zbasis 1)) + s ^ 2 * deltaZ (m - (-zbasis 0 + zbasis 1)) +
    s ^ 2 * deltaZ (m - (-zbasis 0 - zbasis 1))

theorem hasSum_frameInv_mul (s : ℝ) (u : Zd 2 → ℝ) (n : Zd 2) :
    HasSum (fun m => frameInvKernel s m * u (n - m))
      ((1 + 2 * s) ^ 2 * u (n - 0) + -(s * (1 + 2 * s)) * u (n - zbasis 0) +
        -(s * (1 + 2 * s)) * u (n - -zbasis 0) + -(s * (1 + 2 * s)) * u (n - zbasis 1) +
        -(s * (1 + 2 * s)) * u (n - -zbasis 1) + s ^ 2 * u (n - (zbasis 0 + zbasis 1)) +
        s ^ 2 * u (n - (zbasis 0 - zbasis 1)) + s ^ 2 * u (n - (-zbasis 0 + zbasis 1)) +
        s ^ 2 * u (n - (-zbasis 0 - zbasis 1))) := by
  have H := ((((((((hasSum_delta_mul 0 n u ((1 + 2 * s) ^ 2)).add
    (hasSum_delta_mul (zbasis 0) n u (-(s * (1 + 2 * s))))).add
    (hasSum_delta_mul (-zbasis 0) n u (-(s * (1 + 2 * s))))).add
    (hasSum_delta_mul (zbasis 1) n u (-(s * (1 + 2 * s))))).add
    (hasSum_delta_mul (-zbasis 1) n u (-(s * (1 + 2 * s))))).add
    (hasSum_delta_mul (zbasis 0 + zbasis 1) n u (s ^ 2))).add
    (hasSum_delta_mul (zbasis 0 - zbasis 1) n u (s ^ 2))).add
    (hasSum_delta_mul (-zbasis 0 + zbasis 1) n u (s ^ 2))).add
    (hasSum_delta_mul (-zbasis 0 - zbasis 1) n u (s ^ 2))
  convert H using 1
  funext m
  simp only [frameInvKernel]
  ring

theorem summable_frameInvKernel (s : ℝ) : Summable (frameInvKernel s) := by
  have := (hasSum_frameInv_mul s (fun _ => 1) 0).summable
  simpa only [mul_one] using this

/-- The frame mask on `ℤ²` is summable. -/
theorem summable_tensorIdx_two {k : ℤ → ℝ} (hk : Summable k) :
    Summable (tensorIdx (d := 2) k) := by
  have h := summable_mul_of_summable_norm (f := k) (g := k) hk.norm hk.norm
  have e := (piFinTwoEquiv fun _ => ℤ).summable_iff (f := fun p : ℤ × ℤ => k p.1 * k p.2)
  refine (e.2 h).congr fun n => ?_
  simp [tensorIdx, Fin.prod_univ_two]

/-! ## `prop:grid-implicit-euler-principle-frame` -/

/-- **`prop:grid-implicit-euler-principle-frame`.** For `0 < a < 1`, the frame mask
`λ^L_a ⊗ λ^L_a` on `ℤ²` does not have the principle on `𝒩_8`, while on `ℤ` the line mask
`λ^L_a` has the principle on `{±1}`. -/
theorem grid_implicit_euler_principle_frame {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ¬ HasGridImplicitEulerPrinciple nbrs8 (tensorIdx (d := 2) (geomKernel a)) ∧
      HasGridImplicitEulerPrinciple (axisNbrs 1) (fun n : Zd 1 => geomKernel a (n 0)) := by
  set s := a / (1 - a) ^ 2 with hs
  have hs0 : 0 < s := by
    have : 0 < 1 - a := by linarith
    positivity
  have hrec := geomKernel_rec ha0 ha1
  rw [← hs] at hrec
  have hgs := summable_geomKernel ha0.le ha1
  refine ⟨fun hP => ?_, ?_⟩
  · -- the plane: the witness `u = -1_{±e₁±e₂}`
    set κ := tensorIdx (d := 2) (geomKernel a) with hκ
    have hinv : kconv κ (frameInvKernel s) = deltaZ := by
      funext n
      rw [kconv_comm]
      change ∑' m, frameInvKernel s m * κ (n - m) = _
      rw [(hasSum_frameInv_mul s κ n).tsum_eq]
      have hd : deltaZ n = (if n 0 = 0 then 1 else 0) * (if n 1 = 0 then 1 else 0) := by
        have e : n = 0 ↔ n 0 = 0 ∧ n 1 = 0 := by rw [zd2_eq_iff]; rfl
        simp only [deltaZ, e]
        split_ifs <;> simp_all
      rw [hd, ← hrec (n 0), ← hrec (n 1)]
      simp only [hκ, tensorIdx, Fin.prod_univ_two, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
        zbasis00, zbasis01, zbasis10, zbasis11, sub_zero, sub_neg_eq_add,
        add_zero, zero_add, neg_zero]
      ring_nf
    set u : Zd 2 → ℝ := fun n =>
      if (n 0 = 1 ∨ n 0 = -1) ∧ (n 1 = 1 ∨ n 1 = -1) then -1 else 0 with hu
    have hub : ∃ C : ℝ, ∀ n, |u n| ≤ C := ⟨1, fun n => by
      simp only [hu]
      split_ifs <;> norm_num⟩
    set f := kconv (frameInvKernel s) u with hf
    have hfb := kconv_bdd (summable_frameInvKernel s) hub
    have hκu : kconv κ f = u := by
      rw [hf, ← kconv_assoc_bdd (summable_tensorIdx_two hgs) (summable_frameInvKernel s) hub,
        hinv, kconv_deltaZ_left]
    have hu0 : u 0 = 0 := by simp [hu]
    have hmax : IsNMax nbrs8 (kconv κ f) 0 := by
      rw [hκu]
      intro y _
      rw [hu0]
      simp only [hu]
      split_ifs <;> norm_num
    have h1 := (hP f hfb 0).1 hmax
    rw [hκu] at h1
    have hf0 : f 0 = -(4 * s ^ 2) := by
      rw [hf]
      change ∑' m, frameInvKernel s m * u (0 - m) = _
      rw [(hasSum_frameInv_mul s u 0).tsum_eq]
      simp only [hu, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, zbasis00,
        zbasis01, zbasis10, zbasis11]
      norm_num
      ring
    rw [hf0, hu0] at h1
    nlinarith
  · -- the line: the inverse `k_1` and both weights `ς`
    set κ1 : Zd 1 → ℝ := fun n => geomKernel a (n 0) with hκ1
    set k1 : Zd 1 → ℝ := fun m => (1 + 2 * s) * deltaZ (m - 0) + -s * deltaZ (m - zbasis 0) +
      -s * deltaZ (m - -zbasis 0) with hk1
    have hk1u : ∀ (u : Zd 1 → ℝ) (n : Zd 1), kconv k1 u n =
        (1 + 2 * s) * u (n - 0) + -s * u (n - zbasis 0) + -s * u (n - -zbasis 0) :=
      fun u n => (hasSum_lineInv_mul s u n).tsum_eq
    have hk1s : Summable k1 := by
      have := (hasSum_lineInv_mul s (fun _ => 1) 0).summable
      simpa only [mul_one] using this
    have hκs : Summable κ1 :=
      ((Equiv.funUnique (Fin 1) ℤ).summable_iff (f := geomKernel a)).2 hgs
    have hκ : IsSignedKernel κ1 := by
      refine ⟨fun n => ?_, hκs, ?_⟩
      · simp only [hκ1, Pi.neg_apply, geomKernel_symm]
      · have := (Equiv.funUnique (Fin 1) ℤ).tsum_eq (geomKernel a)
        rw [← tsum_geomKernel ha0.le ha1, ← this]
        rfl
    have hinv : kconv κ1 k1 = deltaZ := by
      funext n
      rw [kconv_comm, hk1u]
      have hd : deltaZ n = if n 0 = 0 then 1 else 0 := by
        unfold deltaZ
        congr 1
        exact propext ⟨fun h => by rw [h]; rfl, fun h => by
          funext i; rw [Subsingleton.elim i 0, h]; rfl⟩
      rw [hd, ← hrec (n 0)]
      have e0 : (zbasis 0 : Zd 1) 0 = 1 := by simp [zbasis]
      simp only [hκ1, Pi.sub_apply, Pi.add_apply, sub_zero, sub_neg_eq_add, e0]
      ring
    rw [← coe_nbrs1]
    refine (grid_implicit_euler_principle (d := 1) nbrs1 zero_not_mem_nbrs1 neg_mem_nbrs1 κ1 k1
      hκ hk1s hinv).2 ⟨fun _ => s, fun _ _ => hs0.le, fun u _ x => ?_⟩
    rw [hk1u, nbrs1, Finset.sum_pair zbasis_ne_neg_one, sub_zero, sub_neg_eq_add]
    rw [show x + -zbasis 0 = x - zbasis 0 by abel]
    ring

end Pyramids
