/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.DiscreteHelmholtz
import Pyramids.Defs.Helmholtz
import Pyramids.Line.KconvBdd

/-!
# `lem:mehrstellen-splitting`: the splitting of the Mehrstellen matrix

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `lem:mehrstellen-splitting`. Phase 5, wave 1a.

The indicators of the axis and diagonal neighbours are sums of four shifted point masses, so a
kernel built from them convolves with any input as a finite sum, which is read off against the
weights of `B` and `Δ_9`. The `ℓ¹` norm of `P` is computed from the same decomposition. The
Neumann series converges absolutely on `ℕ × ℤ²`, from `‖λ * μ‖₁ ≤ ‖λ‖₁‖μ‖₁`, and convolving it
with `δ₀ - P` telescopes after an exchange of the two sums.
-/

namespace Pyramids

open AffineHemigroup

/-! ## Points of `ℤ²` -/


/-- **The axis indicator is a sum of four point masses.** -/
theorem axisInd_eq (m : Zd 2) :
    axisInd m = deltaZ (m - zbasis 0) + deltaZ (m - -zbasis 0) + deltaZ (m - zbasis 1) +
      deltaZ (m - -zbasis 1) := by
  simp only [axisInd, Set.indicator_apply, axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_two,
    deltaZ_sub_eq, zd2_eq_iff, Pi.neg_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- **The diagonal indicator is a sum of four point masses.** -/
theorem diagInd_eq (m : Zd 2) :
    diagInd m = deltaZ (m - (zbasis 0 + zbasis 1)) + deltaZ (m - (zbasis 0 - zbasis 1)) +
      deltaZ (m - (-zbasis 0 + zbasis 1)) + deltaZ (m - (-zbasis 0 - zbasis 1)) := by
  simp only [diagInd, Set.indicator_apply, diagNbrs, Set.mem_insert_iff,
    Set.mem_singleton_iff, deltaZ_sub_eq, zd2_eq_iff, Pi.neg_apply, Pi.add_apply, Pi.sub_apply,
    zbasis00, zbasis01, zbasis10, zbasis11]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

theorem axisInd_mul_diagInd (m : Zd 2) : axisInd m * diagInd m = 0 := by
  simp only [axisInd, diagInd, Set.indicator_apply, axisNbrs, diagNbrs, Set.mem_setOf_eq,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, zd2_eq_iff, Pi.neg_apply,
    Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

theorem axisInd_zero_or_one (m : Zd 2) : axisInd m = 0 ∨ axisInd m = 1 := by
  unfold axisInd
  by_cases h : m ∈ axisNbrs 2 <;> simp [h]

theorem diagInd_zero_or_one (m : Zd 2) : diagInd m = 0 ∨ diagInd m = 1 := by
  unfold diagInd
  by_cases h : m ∈ diagNbrs <;> simp [h]

theorem axisInd_zbasis0 : axisInd (zbasis 0) = 1 := by
  unfold axisInd
  rw [Set.indicator_of_mem (show zbasis 0 ∈ axisNbrs 2 from ⟨0, Or.inl rfl⟩)]

theorem diagInd_zbasis0 : diagInd (zbasis 0) = 0 := by
  have := axisInd_mul_diagInd (zbasis 0)
  rwa [axisInd_zbasis0, one_mul] at this

/-! ## Point masses and finite kernels -/

section PointMass

variable {d : ℕ}

theorem hasSum_delta (a : Zd d) (w : ℝ) : HasSum (fun m => w * deltaZ (m - a)) w := by
  simpa using hasSum_delta_mul a 0 (fun _ => (1 : ℝ)) w

/-- `‖λ * μ‖₁ ≤ ‖λ‖₁ ‖μ‖₁`. -/
theorem tsum_abs_kconv_le {lam mu : Zd d → ℝ} (hl : Summable lam) (hm : Summable mu) :
    ∑' n, |kconv lam mu n| ≤ (∑' n, |lam n|) * ∑' n, |mu n| := by
  rw [← tsum_kconv hl.abs hm.abs]
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_kconv hl hm).abs
    (summable_kconv hl.abs hm.abs)
  have := norm_tsum_le_tsum_norm (summable_kconv_term hl hm n).norm
  simp only [Real.norm_eq_abs, abs_mul] at this
  exact this

/-- `‖λ^{*k}‖₁ ≤ ‖λ‖₁^k`. -/
theorem tsum_abs_kpow_le {lam : Zd d → ℝ} (hl : Summable lam) :
    ∀ k, ∑' n, |kpow lam k n| ≤ (∑' n, |lam n|) ^ k
  | 0 => by
    have e : (fun n => |kpow lam 0 n|) = deltaZ := funext fun n => by
      simp only [kpow]
      exact abs_of_nonneg (by unfold deltaZ; split_ifs <;> norm_num)
    rw [e, tsum_deltaZ, pow_zero]
  | k + 1 => by
    rw [kpow, pow_succ]
    exact (tsum_abs_kconv_le (summable_kpow hl k) hl).trans
      (mul_le_mul_of_nonneg_right (tsum_abs_kpow_le hl k) (tsum_nonneg fun _ => abs_nonneg _))

theorem kpow_nonneg {lam : Zd d → ℝ} (hl : ∀ n, 0 ≤ lam n) : ∀ k n, 0 ≤ kpow lam k n
  | 0, n => by simp only [kpow]; unfold deltaZ; split_ifs <;> norm_num
  | k + 1, n => tsum_nonneg fun m => mul_nonneg (kpow_nonneg hl k m) (hl _)

/-! ## The Neumann series -/

variable {P : Zd d → ℝ} (hP : Summable P) (hr : ∑' n, |P n| < 1)
include hP hr

/-- The Neumann series converges absolutely on `ℕ × ℤ^d`. -/
theorem summable_neumann_abs : Summable fun p : ℕ × Zd d => |kpow P p.1 p.2| := by
  rw [summable_prod_of_nonneg (fun p => abs_nonneg _)]
  refine ⟨fun k => (summable_kpow hP k).abs, ?_⟩
  exact Summable.of_nonneg_of_le (fun k => tsum_nonneg fun _ => abs_nonneg _)
    (fun k => tsum_abs_kpow_le hP k)
    (summable_geometric_of_lt_one (tsum_nonneg fun _ => abs_nonneg _) hr)

theorem summable_neumann : Summable fun p : ℕ × Zd d => kpow P p.1 p.2 :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using summable_neumann_abs hP hr)

theorem summable_neumann_sum : Summable fun n => ∑' k, kpow P k n :=
  (summable_neumann hP hr).prod_symm.prod

theorem summable_neumann_at (n : Zd d) : Summable fun k => kpow P k n :=
  (summable_neumann hP hr).prod_symm.prod_factor n

/-- `P * ∑ₖ P^{*k} = ∑ₖ P^{*(k+1)}`, pointwise. -/
theorem kconv_neumann (n : Zd d) :
    kconv P (fun j => ∑' k, kpow P k j) n = ∑' k, kpow P (k + 1) n := by
  unfold kconv
  obtain ⟨C, hC⟩ := bounded_of_summable_Z hP
  let e : ℕ × Zd d ≃ ℕ × Zd d :=
    { toFun := fun p => (p.1, n - p.2)
      invFun := fun p => (p.1, n - p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : Summable fun p : ℕ × Zd d => |kpow P p.1 (n - p.2)| :=
    e.summable_iff.2 (summable_neumann_abs hP hr)
  have hF : Summable fun p : ℕ × Zd d => P p.2 * kpow P p.1 (n - p.2) := by
    refine Summable.of_norm_bounded (h1.mul_left C) fun p => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  simp_rw [← tsum_mul_left]
  rw [hF.tsum_comm (f := fun k m => P m * kpow P k (n - m))]
  congr 1
  funext k
  change _ = kconv (kpow P k) P n
  rw [kconv_comm]
  rfl

/-- `(δ₀ - P) * ∑ₖ P^{*k} = δ₀`. -/
theorem kconv_neumann_inv :
    kconv (fun m => deltaZ m - P m) (fun j => ∑' k, kpow P k j) = deltaZ := by
  funext n
  have hS := summable_neumann_sum hP hr
  obtain ⟨C, hC⟩ := bounded_of_summable_Z hS
  have hs1 := summable_bounded_mul summable_deltaZ hC n
  have hs2 := summable_bounded_mul hP hC n
  have e1 : kconv (fun m => deltaZ m - P m) (fun j => ∑' k, kpow P k j) n =
      kconv deltaZ (fun j => ∑' k, kpow P k j) n - kconv P (fun j => ∑' k, kpow P k j) n := by
    unfold kconv
    rw [← hs1.tsum_sub hs2]
    congr 1
    funext m
    ring
  rw [e1, kconv_deltaZ_left, kconv_neumann hP hr, (summable_neumann_at hP hr n).tsum_eq_zero_add]
  simp only [kpow]
  ring

end PointMass

/-! ## The splitting -/

theorem mehrstellenAlpha0_pos {ν : ℝ} (hν : 0 ≤ ν) : 0 < mehrstellenAlpha0 ν := by
  unfold mehrstellenAlpha0; positivity

/-- The kernel `α_0(δ₀ - P)` has the weights `α_0`, `1/12 - (2/3)ν`, `-(1/6)ν`. -/
theorem mehrstellen_kernel_eq {ν : ℝ} (hν : 0 ≤ ν) (m : Zd 2) :
    mehrstellenAlpha0 ν * (deltaZ m - mehrstellenP ν m) =
      mehrstellenAlpha0 ν * deltaZ m + (1 / 12 - 2 / 3 * ν) * axisInd m -
        1 / 6 * ν * diagInd m := by
  have hα := (mehrstellenAlpha0_pos hν).ne'
  unfold mehrstellenP
  field_simp
  ring

/-- `|P(m)| = |c₁| 1_{𝒩_4}(m) + |c₂| 1_{diag}(m)`. -/
theorem abs_mehrstellenP (ν : ℝ) (m : Zd 2) :
    |mehrstellenP ν m| = |(2 / 3 * ν - 1 / 12) / mehrstellenAlpha0 ν| * axisInd m +
      |1 / 6 * ν / mehrstellenAlpha0 ν| * diagInd m := by
  have hAD := axisInd_mul_diagInd m
  unfold mehrstellenP
  rcases axisInd_zero_or_one m with ha | ha <;> rcases diagInd_zero_or_one m with hb | hb <;>
    rw [ha, hb] at hAD ⊢ <;> simp at hAD ⊢

/-- **`lem:mehrstellen-splitting`.** With `ν_h = t²/h²`: `B - t²Δ_9 = α_0(δ₀ - P)` (as operators,
for every input), `‖P‖₁ < 1`, `α_0⁻¹ ∑_{k ≥ 0} P^{*k}` is a summable convolution inverse of
`α_0(δ₀ - P)` (on both sides), `P ≥ 0` iff `ν_h ≥ 1/8`, and then the inverse is nonnegative. -/
theorem mehrstellen_splitting {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    (∀ (u : Zd 2 → ℝ) (n : Zd 2), mehrstellenB h u n - t ^ 2 * ninePointLap h u n =
        kconv (fun m => mehrstellenAlpha0 (t ^ 2 / h ^ 2) *
          (deltaZ m - mehrstellenP (t ^ 2 / h ^ 2) m)) u n) ∧
      Summable (fun n => |mehrstellenP (t ^ 2 / h ^ 2) n|) ∧
      ∑' n, |mehrstellenP (t ^ 2 / h ^ 2) n| < 1 ∧
      Summable (mehrstellenInverse (t ^ 2 / h ^ 2)) ∧
      kconv (fun m => mehrstellenAlpha0 (t ^ 2 / h ^ 2) *
          (deltaZ m - mehrstellenP (t ^ 2 / h ^ 2) m)) (mehrstellenInverse (t ^ 2 / h ^ 2)) =
        deltaZ ∧
      kconv (mehrstellenInverse (t ^ 2 / h ^ 2)) (fun m => mehrstellenAlpha0 (t ^ 2 / h ^ 2) *
          (deltaZ m - mehrstellenP (t ^ 2 / h ^ 2) m)) = deltaZ ∧
      ((∀ n, 0 ≤ mehrstellenP (t ^ 2 / h ^ 2) n) ↔ 1 / 8 ≤ t ^ 2 / h ^ 2) ∧
      (1 / 8 ≤ t ^ 2 / h ^ 2 → ∀ n, 0 ≤ mehrstellenInverse (t ^ 2 / h ^ 2) n) := by
  have hh2 : h ^ 2 ≠ 0 := by positivity
  have hν0 : 0 < t ^ 2 / h ^ 2 := by positivity
  have hαpos := mehrstellenAlpha0_pos hν0.le
  have hα := hαpos.ne'
  -- the operator identity
  have hop : ∀ (u : Zd 2 → ℝ) (n : Zd 2), mehrstellenB h u n - t ^ 2 * ninePointLap h u n =
      kconv (fun m => mehrstellenAlpha0 (t ^ 2 / h ^ 2) *
        (deltaZ m - mehrstellenP (t ^ 2 / h ^ 2) m)) u n := by
    intro u n
    have H := ((((((((hasSum_delta_mul 0 n u (mehrstellenAlpha0 (t ^ 2 / h ^ 2))).add
      (hasSum_delta_mul (zbasis 0) n u (1 / 12 - 2 / 3 * (t ^ 2 / h ^ 2)))).add
      (hasSum_delta_mul (-zbasis 0) n u (1 / 12 - 2 / 3 * (t ^ 2 / h ^ 2)))).add
      (hasSum_delta_mul (zbasis 1) n u (1 / 12 - 2 / 3 * (t ^ 2 / h ^ 2)))).add
      (hasSum_delta_mul (-zbasis 1) n u (1 / 12 - 2 / 3 * (t ^ 2 / h ^ 2)))).add
      (hasSum_delta_mul (zbasis 0 + zbasis 1) n u (-(1 / 6 * (t ^ 2 / h ^ 2))))).add
      (hasSum_delta_mul (zbasis 0 - zbasis 1) n u (-(1 / 6 * (t ^ 2 / h ^ 2))))).add
      (hasSum_delta_mul (-zbasis 0 + zbasis 1) n u (-(1 / 6 * (t ^ 2 / h ^ 2))))).add
      (hasSum_delta_mul (-zbasis 0 - zbasis 1) n u (-(1 / 6 * (t ^ 2 / h ^ 2))))
    symm
    refine HasSum.tsum_eq ?_
    convert H using 1
    · funext m
      beta_reduce
      rw [mehrstellen_kernel_eq hν0.le, axisInd_eq, diagInd_eq,
        show deltaZ m = deltaZ (m - 0) by rw [sub_zero]]
      ring
    · have p1 : n - (zbasis 0 + zbasis 1) = n - zbasis 0 - zbasis 1 := by abel
      have p2 : n - (zbasis 0 - zbasis 1) = n - zbasis 0 + zbasis 1 := by abel
      have p3 : n - (-zbasis 0 + zbasis 1) = n + zbasis 0 - zbasis 1 := by abel
      have p4 : n - (-zbasis 0 - zbasis 1) = n + zbasis 0 + zbasis 1 := by abel
      rw [p1, p2, p3, p4, sub_zero, sub_neg_eq_add, sub_neg_eq_add]
      simp only [mehrstellenB, gridLap, ninePointLap, Fin.sum_univ_two, mehrstellenAlpha0]
      field_simp
      ring
  -- the `ℓ¹` norm of `P`
  set ν := t ^ 2 / h ^ 2 with hν
  set c₁ := (2 / 3 * ν - 1 / 12) / mehrstellenAlpha0 ν with hc₁
  set c₂ := 1 / 6 * ν / mehrstellenAlpha0 ν with hc₂
  have habs : HasSum (fun n => |mehrstellenP ν n|) (4 * |c₁| + 4 * |c₂|) := by
    have H := (((((((hasSum_delta (d := 2) (zbasis 0) |c₁|).add
      (hasSum_delta (d := 2) (-zbasis 0) |c₁|)).add
      (hasSum_delta (d := 2) (zbasis 1) |c₁|)).add (hasSum_delta (d := 2) (-zbasis 1) |c₁|)).add
      (hasSum_delta (d := 2) (zbasis 0 + zbasis 1) |c₂|)).add
      (hasSum_delta (d := 2) (zbasis 0 - zbasis 1) |c₂|)).add
      (hasSum_delta (d := 2) (-zbasis 0 + zbasis 1) |c₂|)).add
      (hasSum_delta (d := 2) (-zbasis 0 - zbasis 1) |c₂|)
    convert H using 1
    · funext m
      rw [abs_mehrstellenP, axisInd_eq, diagInd_eq]
      ring
    · ring
  have hlt : 4 * |c₁| + 4 * |c₂| < 1 := by
    have h1 : |2 / 3 * ν - 1 / 12| < 1 / 6 + 2 / 3 * ν := abs_lt.2 ⟨by linarith, by linarith⟩
    have e : 4 * |c₁| + 4 * |c₂| =
        (4 * |2 / 3 * ν - 1 / 12| + 4 * (1 / 6 * ν)) / mehrstellenAlpha0 ν := by
      rw [hc₁, hc₂, abs_div, abs_div, abs_of_pos hαpos,
        abs_of_pos (by positivity : 0 < 1 / 6 * ν)]
      ring
    rw [e, div_lt_one hαpos]
    unfold mehrstellenAlpha0
    linarith
  have hPs : Summable (mehrstellenP ν) :=
    Summable.of_norm (by simpa only [Real.norm_eq_abs] using habs.summable)
  have hr : ∑' n, |mehrstellenP ν n| < 1 := habs.tsum_eq ▸ hlt
  -- the inverse
  have hinv : kconv (fun m => mehrstellenAlpha0 ν * (deltaZ m - mehrstellenP ν m))
      (mehrstellenInverse ν) = deltaZ := by
    funext n
    rw [← congrFun (kconv_neumann_inv hPs hr) n]
    unfold kconv mehrstellenInverse
    congr 1
    funext m
    field_simp
  refine ⟨hop, habs.summable, hr, (summable_neumann_sum hPs hr).mul_left _, hinv,
    by rw [kconv_comm, hinv], ⟨fun hP0 => ?_, fun h8 n => ?_⟩, fun h8 n => ?_⟩
  · have := hP0 (zbasis 0)
    rw [mehrstellenP, axisInd_zbasis0, diagInd_zbasis0, mul_one, mul_zero, add_zero] at this
    have := mul_nonneg this hαpos.le
    rw [div_mul_cancel₀ _ hα] at this
    linarith
  · unfold mehrstellenP
    have h1 : 0 ≤ (2 / 3 * ν - 1 / 12) / mehrstellenAlpha0 ν :=
      div_nonneg (by linarith) hαpos.le
    have h2 : 0 ≤ 1 / 6 * ν / mehrstellenAlpha0 ν := by positivity
    have h3 : 0 ≤ axisInd n := Set.indicator_nonneg (fun _ _ => zero_le_one) n
    have h4 : 0 ≤ diagInd n := Set.indicator_nonneg (fun _ _ => zero_le_one) n
    exact add_nonneg (mul_nonneg h1 h3) (mul_nonneg h2 h4)
  · have hP0 : ∀ n, 0 ≤ mehrstellenP ν n := by
      intro n
      unfold mehrstellenP
      have h1 : 0 ≤ (2 / 3 * ν - 1 / 12) / mehrstellenAlpha0 ν :=
        div_nonneg (by linarith) hαpos.le
      have h2 : 0 ≤ 1 / 6 * ν / mehrstellenAlpha0 ν := by positivity
      have h3 : 0 ≤ axisInd n := Set.indicator_nonneg (fun _ _ => zero_le_one) n
      have h4 : 0 ≤ diagInd n := Set.indicator_nonneg (fun _ _ => zero_le_one) n
      exact add_nonneg (mul_nonneg h1 h3) (mul_nonneg h2 h4)
    exact mul_nonneg (inv_nonneg.2 hαpos.le) (tsum_nonneg fun k => kpow_nonneg hP0 k n)

end Pyramids
