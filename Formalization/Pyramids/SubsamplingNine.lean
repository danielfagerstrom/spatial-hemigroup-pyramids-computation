/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SubsamplingGrid
import Pyramids.Helmholtz.NinePointFamily

/-!
# `prop:helmholtz-subsampling`(5): the nine-point family in the plane

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:helmholtz-subsampling`, clause (5)
(review round 2 of the computation paper, 2026-11-28, S6).

**The route** is the one of clause (3) (`subsampling_not_exact`), with the nine-point equation in
place of the five-point one. Write `ℤ² = ℤ × ℤ` and `c = t²/h²`. The nine-point operator is
`(1 - t²Δ_9)u = u - (c/6)(4∑_{±eᵢ}u(· ± eᵢ) + ∑_{±e₁±e₂}u(· ± e₁ ± e₂) - 20u)`; summed against
`cos(ψn₂)` over the second coordinate, with `φ(n₂ - 1) + φ(n₂ + 1) = 2cos ψ φ(n₂)`, it becomes
`A_ψ T(n₁) - μ_ψ(T(n₁ + 1) + T(n₁ - 1))` with `A_ψ = 1 + (10/3)c - (4/3)c cos ψ` and
`μ_ψ = c(2 + cos ψ)/3 > 0` (`twist_nine_eqn`). This is the transverse slice
`B_ψ(1 + ν_ψ g)` of the symbol, `B_ψ = 1 + 2c(1 - cos ψ) = A_ψ - 2μ_ψ`, `ν_ψ = μ_ψ/B_ψ`. By
induction on the index and the uniqueness of bounded solutions on the line
(`line_of_recursion`), the twisted marginal of the member of index `γ` is a multiple of the member
of index `γ` of the line family whose ratio `a` has `a + a⁻¹ = A_ψ/μ_ψ = 2 + B_ψ/μ_ψ`
(`twist_ninePointFamily`). At `ψ = 2πr/q` the ratio is largest at `r = 0` alone, since
`B_ψ c - μ_ψ = c(1 - cos ψ)(1/3 + 2c) > 0` for `cos ψ < 1`; the coarse member's axis marginal is
`T_0`, one polynomial-times-geometric sequence; and Step 3 (`one_ratio`) forces the positive terms
`r ≠ 0` to vanish, as in clause (3).
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Finset
open scoped Topology Real

/-! ## The nine-point family one index up -/

/-- **`(1 - t²Δ_9)(κ^9_t)^{*(γ+1)} = (κ^9_t)^{*γ}`.** -/
theorem ninePointFamily_succ_eqn {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (γ : ℕ) (n : Zd 2) :
    ninePointFamily h t (γ + 1) n - t ^ 2 * ninePointLap h (ninePointFamily h t (γ + 1)) n =
      ninePointFamily h t γ n := by
  have hK := isProbKernel_ninePointHelmholtz hh ht
  have hσ := isProbKernel_ninePointStep
  have hs := summable_kpow hK.2.1 γ
  have ha : 0 < 10 / 3 * (t ^ 2 / h ^ 2) := by positivity
  have hKσ : Summable (kconv (ninePointHelmholtz h t) ninePointStep) :=
    summable_kconv hK.2.1 hσ.2.1
  have hδ : (fun m => (1 + 10 / 3 * (t ^ 2 / h ^ 2)) * ninePointHelmholtz h t m +
      (-(10 / 3 * (t ^ 2 / h ^ 2))) * kconv (ninePointHelmholtz h t) ninePointStep m) =
      deltaZ := by
    funext m
    have := stepResolvent_eqn hσ ha m
    rw [← ninePointHelmholtz_eq h t] at this
    linarith
  have hlin := congrFun (kconv_add_smul_right hs hK.2.1 hKσ (1 + 10 / 3 * (t ^ 2 / h ^ 2))
    (-(10 / 3 * (t ^ 2 / h ^ 2)))) n
  rw [hδ, kconv_deltaZ_right] at hlin
  have hassoc := congrFun (kconv_assoc hs hK.2.1 hσ.2.1) n
  rw [ninePoint_op_eq hh]
  simp only [ninePointFamily, kpow] at hlin hassoc ⊢
  rw [hassoc]
  linarith

/-! ## Twisted marginals of the nine-point operator -/

/-- `∑_{n'} (u(n₁, n' + eⱼ) + u(n₁, n' - eⱼ)) φ_θ(n') = 2cos θⱼ T_θu(n₁)`. -/
theorem hasSum_twist_pair {k : ℕ} (θ : Fin k → ℝ) {u : Zd (k + 1) → ℝ} (hu : Summable u)
    (n₁ : ℤ) (j : Fin k) :
    HasSum (fun n' => (u (Fin.cons n₁ (n' + zbasis j)) + u (Fin.cons n₁ (n' - zbasis j))) *
      cosWeight θ n') (2 * Real.cos (θ j) * twist θ u n₁) := by
  have H0 : HasSum (fun n' => u (Fin.cons n₁ n') * cosWeight θ n') (twist θ u n₁) :=
    (summable_fiber_twist hu θ n₁).hasSum
  have hfib := (summable_cons hu).prod_factor n₁
  have hbd : ∀ (v : Zd k → ℝ), (∀ n, |v n| ≤ 1) →
      Summable fun n' : Zd k => u (Fin.cons n₁ n') * v n' := fun v hv =>
    Summable.of_norm_bounded hfib.norm fun n' => by
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv n')
  have A1 := (hbd (fun m => cosWeight θ (m - zbasis j)) fun m => abs_cosWeight_le θ _).hasSum
  have A2 := (hbd (fun m => cosWeight θ (m + zbasis j)) fun m => abs_cosWeight_le θ _).hasSum
  have hsum : HasSum (fun m => u (Fin.cons n₁ m) * cosWeight θ (m - zbasis j) +
      u (Fin.cons n₁ m) * cosWeight θ (m + zbasis j)) (2 * Real.cos (θ j) * twist θ u n₁) := by
    refine (H0.mul_left (2 * Real.cos (θ j))).congr_fun fun m => ?_
    rw [← mul_add, cosWeight_shift]
    ring
  have hval := (A1.add A2).unique hsum
  have B1 := hasSum_shift A1 (zbasis j)
  have B2 := hasSum_shift A2 (-zbasis j)
  rw [← hval]
  refine (B1.add B2).congr_fun fun n' => ?_
  simp only [add_sub_cancel_right, ← sub_eq_add_neg, sub_add_cancel]
  ring

theorem cons2_add_e0 (a : ℤ) (n' : Zd 1) :
    (Fin.cons a n' : Zd 2) + zbasis 0 = Fin.cons (a + 1) n' :=
  cons_add_zbasis_zero (k := 1) a n'

theorem cons2_sub_e0 (a : ℤ) (n' : Zd 1) :
    (Fin.cons a n' : Zd 2) - zbasis 0 = Fin.cons (a - 1) n' :=
  cons_sub_zbasis_zero (k := 1) a n'

theorem cons2_add_e1 (a : ℤ) (n' : Zd 1) :
    (Fin.cons a n' : Zd 2) + zbasis 1 = Fin.cons a (n' + zbasis 0) :=
  cons_add_zbasis_succ (k := 1) a n' 0

theorem cons2_sub_e1 (a : ℤ) (n' : Zd 1) :
    (Fin.cons a n' : Zd 2) - zbasis 1 = Fin.cons a (n' - zbasis 0) :=
  cons_sub_zbasis_succ (k := 1) a n' 0

/-- **The twisted marginal of `(1 - t²Δ_9)u = w`**:
`A_ψ T_ψu(n) - μ_ψ(T_ψu(n+1) + T_ψu(n-1)) = T_ψw(n)`, with `c = t²/h²`,
`A_ψ = 1 + (10/3)c - (4/3)c cos ψ` and `μ_ψ = c(2 + cos ψ)/3`, `ψ = θ₀`. -/
theorem twist_nine_eqn (θ : Fin 1 → ℝ) {h t : ℝ} {u w : Zd 2 → ℝ} (hu : Summable u)
    (he : ∀ n, u n - t ^ 2 * ninePointLap h u n = w n) (n₁ : ℤ) :
    (1 + 10 / 3 * (t ^ 2 / h ^ 2) - 4 / 3 * (t ^ 2 / h ^ 2) * Real.cos (θ 0)) * twist θ u n₁ -
        t ^ 2 / h ^ 2 * (2 + Real.cos (θ 0)) / 3 * (twist θ u (n₁ + 1) + twist θ u (n₁ - 1)) =
      twist θ w n₁ := by
  have H : ∀ a : ℤ, HasSum (fun n' => u (Fin.cons a n') * cosWeight θ n') (twist θ u a) :=
    fun a => (summable_fiber_twist hu θ a).hasSum
  have P : ∀ a : ℤ, HasSum (fun n' => (u (Fin.cons a (n' + zbasis 0)) +
      u (Fin.cons a (n' - zbasis 0))) * cosWeight θ n') (2 * Real.cos (θ 0) * twist θ u a) :=
    fun a => hasSum_twist_pair θ hu a 0
  have hsum := ((((H n₁).mul_left (1 + 20 / 6 * (t ^ 2 / h ^ 2))).sub
    (((H (n₁ + 1)).add (H (n₁ - 1))).mul_left (4 / 6 * (t ^ 2 / h ^ 2)))).sub
      ((P n₁).mul_left (4 / 6 * (t ^ 2 / h ^ 2)))).sub
        (((P (n₁ + 1)).add (P (n₁ - 1))).mul_left (1 / 6 * (t ^ 2 / h ^ 2)))
  have hw : HasSum (fun n' => w (Fin.cons n₁ n') * cosWeight θ n')
      ((1 + 20 / 6 * (t ^ 2 / h ^ 2)) * twist θ u n₁ -
        4 / 6 * (t ^ 2 / h ^ 2) * (twist θ u (n₁ + 1) + twist θ u (n₁ - 1)) -
        4 / 6 * (t ^ 2 / h ^ 2) * (2 * Real.cos (θ 0) * twist θ u n₁) -
        1 / 6 * (t ^ 2 / h ^ 2) * (2 * Real.cos (θ 0) * twist θ u (n₁ + 1) +
          2 * Real.cos (θ 0) * twist θ u (n₁ - 1))) := by
    refine hsum.congr_fun fun n' => ?_
    rw [← he, ninePointLap]
    simp only [Fin.sum_univ_two, cons2_add_e0, cons2_sub_e0, cons2_add_e1, cons2_sub_e1]
    ring
  change _ = ∑' n', w (Fin.cons n₁ n') * cosWeight θ n'
  rw [hw.tsum_eq]
  ring

/-! ## The line recursion -/

/-- **A sequence of summable kernels on `ℤ` that starts at `δ₀` and solves
`A T_{γ+1}(n) - μ(T_{γ+1}(n+1) + T_{γ+1}(n-1)) = T_γ(n)`, with `A = μ(2 + h₁²/t₁²)`, is
`(c₁/μ)^γ` times the line family of range `t₁` on `h₁ℤ`**, `c₁ = t₁²/h₁²`: the induction of
`twist_helmKernel`, with any coefficient `μ > 0`. -/
theorem line_of_recursion {μ A h₁ t₁ : ℝ} (hμ : 0 < μ) (hh₁ : 0 < h₁) (ht₁ : 0 < t₁)
    (hA : A = μ * (2 + h₁ ^ 2 / t₁ ^ 2)) (T : ℕ → ℤ → ℝ)
    (h0 : ∀ n, T 0 n = if n = 0 then 1 else 0) (hs : ∀ γ, Summable (T γ))
    (hrec : ∀ γ n, A * T (γ + 1) n - μ * (T (γ + 1) (n + 1) + T (γ + 1) (n - 1)) = T γ n) :
    ∀ (γ : ℕ) (n : ℤ), T γ n = (t₁ ^ 2 / h₁ ^ 2 / μ) ^ γ * lineHelmKernel h₁ t₁ γ n := by
  intro γ
  induction γ with
  | zero =>
    intro n
    have hiff : ((fun _ : Fin 1 => n) = 0) ↔ n = 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    rw [pow_zero, one_mul, h0, lineHelmKernel, helmKernel, kpow, deltaZ]
    simp only [hiff]
  | succ γ ih =>
    have hL := lineHelmKernel_succ_eqn hh₁ ht₁ γ
    obtain ⟨a, ha0, ha1, hab⟩ := root_of_range hh₁ ht₁
    set c₁ := t₁ ^ 2 / h₁ ^ 2 with hc₁
    set B := 2 + h₁ ^ 2 / t₁ ^ 2 with hB
    have hBc : B * c₁ = 1 + 2 * c₁ := by
      rw [hB, hc₁]
      field_simp
      ring
    set ρ := (c₁ / μ) ^ γ / μ with hρ
    have hr : (c₁ / μ) ^ (γ + 1) = ρ * c₁ := by rw [hρ, pow_succ]; ring
    set e : ℤ → ℝ := fun n => T (γ + 1) n - (c₁ / μ) ^ (γ + 1) * lineHelmKernel h₁ t₁ (γ + 1) n
      with he
    have hb : ∃ C, ∀ n, |e n| ≤ C := bounded_of_summable ((hs (γ + 1)).sub
      ((summable_lineHelmKernel hh₁ ht₁ _).mul_left _))
    have hrec' : ∀ n, e (n + 1) + e (n - 1) = (a + a⁻¹) * e n := by
      intro n
      have h1 := hrec γ n
      rw [ih n, hA] at h1
      have h1' : B * T (γ + 1) n - (T (γ + 1) (n + 1) + T (γ + 1) (n - 1)) =
          ρ * lineHelmKernel h₁ t₁ γ n := by
        rw [hρ, div_mul_eq_mul_div, eq_div_iff hμ.ne']
        linear_combination h1
      have h2 := hL n
      simp only [he]
      rw [hab, hr]
      linear_combination (-1 : ℝ) * h1' + ρ * h2 +
        (ρ * lineHelmKernel h₁ t₁ (γ + 1) n) * hBc
    have hz := helm_homog_zero ha0 ha1 hb hrec'
    intro n
    have := congrFun hz n
    simp only [he, Pi.zero_apply] at this
    linarith

/-- **Each twisted marginal of `(κ^9_t)^{*γ}` is a multiple of the member of index `γ` of the
family on a line**: if `A_ψ = μ_ψ(2 + h₁²/t₁²)`, then
`T_ψ((κ^9_t)^{*γ}) = (c₁/μ_ψ)^γ λ^{(h₁,γ)}_{t₁}`, `c₁ = t₁²/h₁²`, `ψ = θ₀`. -/
theorem twist_ninePointFamily (θ : Fin 1 → ℝ) {h t h₁ t₁ : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hh₁ : 0 < h₁) (ht₁ : 0 < t₁)
    (hA : 1 + 10 / 3 * (t ^ 2 / h ^ 2) - 4 / 3 * (t ^ 2 / h ^ 2) * Real.cos (θ 0) =
      t ^ 2 / h ^ 2 * (2 + Real.cos (θ 0)) / 3 * (2 + h₁ ^ 2 / t₁ ^ 2)) :
    ∀ (γ : ℕ) (n : ℤ), twist θ (ninePointFamily h t γ) n =
      (t₁ ^ 2 / h₁ ^ 2 / (t ^ 2 / h ^ 2 * (2 + Real.cos (θ 0)) / 3)) ^ γ *
        lineHelmKernel h₁ t₁ γ n := by
  have hμ : 0 < t ^ 2 / h ^ 2 * (2 + Real.cos (θ 0)) / 3 := by
    have := Real.neg_one_le_cos (θ 0)
    have : 0 < t ^ 2 / h ^ 2 := by positivity
    apply div_pos (mul_pos this (by linarith)) (by norm_num)
  have hK := isProbKernel_ninePointHelmholtz hh ht
  refine line_of_recursion hμ hh₁ ht₁ hA (fun γ n => twist θ (ninePointFamily h t γ) n)
    (fun n => ?_) (fun γ => summable_twist (summable_kpow hK.2.1 γ) θ) (fun γ n => ?_)
  · change twist θ (kpow (ninePointHelmholtz h t) 0) n = _
    rw [kpow]
    exact twist_deltaZ θ n
  · exact twist_nine_eqn θ (summable_kpow hK.2.1 (γ + 1)) (ninePointFamily_succ_eqn hh ht γ) n

/-! ## Clause (5) -/

/-- **The subsample of `Λ^9_t := (κ^9_t)^{*γ}` by `q` is exact**: the kernel
`m ↦ Λ^9_t(qm)` equals `C Λ^9_{t'}` on the coarse grid `qhℤ²` for some `C > 0`, `t' > 0` and
integer `γ' ≥ 1` (`prop:helmholtz-subsampling`(5)), the nine-point twin of
`IsExactSubsample`. -/
def IsExactSubsampleNine (h : ℝ) (q : ℕ) (t : ℝ) (γ : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ t' : ℝ, 0 < t' ∧ ∃ γ' : ℕ, 1 ≤ γ' ∧
    ∀ m : Zd 2, ninePointFamily h t γ ((q : ℤ) • m) = C * ninePointFamily (q * h) t' γ' m

/-- **`prop:helmholtz-subsampling`(5)**, the nine-point family in the plane: for an integer
`q ≥ 2`, every `t > 0` and every integer `γ ≥ 1`, the subsample of the nine-point member of index
`γ` and range `t` on `hℤ²` is not a multiple `C > 0` of a nine-point member of any range `t' > 0`
and any index `γ' ≥ 1` on `qhℤ²`. -/
theorem subsampling_nine_point_not_exact {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ}
    (hγ : 1 ≤ γ) {t : ℝ} (ht : 0 < t) : ¬ IsExactSubsampleNine h q t γ := by
  rintro ⟨C, hC, t', ht', γ', hγ', hex⟩
  obtain ⟨j, rfl⟩ : ∃ j, γ = j + 1 := ⟨γ - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', γ' = j' + 1 := ⟨γ' - 1, by omega⟩
  have hq0 : 0 < q := by omega
  haveI : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqh : 0 < (q : ℝ) * h := by positivity
  -- the fine kernel and its twisted marginals, one line per transverse residue `r`
  have hu : Summable (ninePointFamily h t (j + 1)) :=
    summable_kpow (isProbKernel_ninePointHelmholtz hh ht).2.1 _
  have hsub := fun M : ℕ => sum_twist (k := 1) hq0 hu ((q : ℤ) * M)
  have hcoarseT := twist_ninePointFamily (fun _ : Fin 1 => (0 : ℝ)) hqh ht' hqh ht' (by
    simp only [Real.cos_zero]
    field_simp
    ring) (j' + 1)
  set c := t ^ 2 / h ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set θ : (Fin 1 → Fin q) → Fin 1 → ℝ := fun r i => 2 * π * (r i : ℕ) / q with hθ
  have hcos1 : ∀ r, r ≠ 0 → Real.cos (θ r 0) < 1 := by
    intro r hr
    have hi : r 0 ≠ 0 := by
      intro h0
      exact hr (funext fun i => by rw [Subsingleton.elim i 0, h0]; rfl)
    have hi' : 0 < (r 0 : ℕ) := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
    exact cos_root_lt_one hi' (r 0).2
  have hcos0 : Real.cos (θ 0 0) = 1 := by simp [hθ]
  set Bq : (Fin 1 → Fin q) → ℝ := fun r => 1 + 2 * c * (1 - Real.cos (θ r 0)) with hBq
  set μ : (Fin 1 → Fin q) → ℝ := fun r => c * (2 + Real.cos (θ r 0)) / 3 with hμ
  have hBpos : ∀ r, 0 < Bq r := fun r => by
    have h1 : 0 ≤ 1 - Real.cos (θ r 0) := by linarith [Real.cos_le_one (θ r 0)]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by positivity) h1)
  have hμpos : ∀ r, 0 < μ r := fun r =>
    div_pos (mul_pos hc0 (by linarith [Real.neg_one_le_cos (θ r 0)])) (by norm_num)
  set t₁ : (Fin 1 → Fin q) → ℝ := fun r => Real.sqrt (μ r / Bq r) with ht₁
  have ht₁0 : ∀ r, 0 < t₁ r := fun r => Real.sqrt_pos.2 (div_pos (hμpos r) (hBpos r))
  have ht₁sq : ∀ r, t₁ r ^ 2 = μ r / Bq r := fun r =>
    Real.sq_sqrt (div_pos (hμpos r) (hBpos r)).le
  have hinv : ∀ r, 1 ^ 2 / t₁ r ^ 2 = Bq r / μ r := fun r => by
    rw [ht₁sq, one_pow, one_div_div]
  have hA : ∀ r, 1 + 10 / 3 * c - 4 / 3 * c * Real.cos (θ r 0) =
      μ r * (2 + 1 ^ 2 / t₁ r ^ 2) := by
    intro r
    have hμne := (hμpos r).ne'
    rw [hinv, mul_add, mul_div_cancel₀ (Bq r) hμne]
    simp only [hμ, hBq]
    ring
  choose a ha0 ha1 hab using fun r => root_of_range one_pos (ht₁0 r)
  have hab' : ∀ r, a r + (a r)⁻¹ = 2 + Bq r / μ r := by
    intro r
    rw [hab, hinv]
  have hlt : ∀ r, r ≠ 0 → a r < a 0 := by
    intro r hr
    refine lt_of_add_inv_lt (ha0 0) (ha0 r) (ha1 0) (ha1 r) ?_
    rw [hab', hab']
    have hkey : Bq r * μ 0 - Bq 0 * μ r = c * (1 - Real.cos (θ r 0)) * (1 / 3 + 2 * c) := by
      simp only [hBq, hμ, hcos0]
      ring
    have hpos : 0 < c * (1 - Real.cos (θ r 0)) * (1 / 3 + 2 * c) :=
      mul_pos (mul_pos hc0 (by linarith [hcos1 r hr])) (by positivity)
    have : Bq 0 / μ 0 < Bq r / μ r := by
      rw [div_lt_div_iff₀ (hμpos 0) (hμpos r)]
      linarith
    linarith
  set w : (Fin 1 → Fin q) → ℝ := fun r => (t₁ r ^ 2 / 1 ^ 2 / μ r) ^ (j + 1) *
    (1 - a r) ^ (2 * (j + 1)) with hw
  have hw0 : ∀ r, 0 < w r := fun r => by
    have := ht₁0 r
    have := hμpos r
    have : 0 < 1 - a r := by linarith [ha1 r]
    positivity
  have htw : ∀ r (N : ℕ), twist (θ r) (ninePointFamily h t (j + 1)) N =
      w r * a r ^ N * (linePoly j (a r ^ 2)).eval (N : ℝ) := by
    intro r N
    rw [twist_ninePointFamily (θ r) hh ht one_pos (ht₁0 r) (hA r) (j + 1) N,
      lineHelmKernel_eq one_pos (ht₁0 r) (ha0 r) (ha1 r) (hab r)]
    simp only [hw, hμ]
    ring
  -- the coarse member
  obtain ⟨a', ha0', ha1', hab''⟩ := root_of_range hqh ht'
  set K' := (1 - a') ^ (2 * (j' + 1)) with hK'
  have hK0' : 0 < K' := pow_pos (by linarith) _
  have hratio : t' ^ 2 / ((q : ℝ) * h) ^ 2 /
      (t' ^ 2 / ((q : ℝ) * h) ^ 2 * (2 + Real.cos ((fun _ : Fin 1 => (0 : ℝ)) 0)) / 3) = 1 := by
    rw [Real.cos_zero, show t' ^ 2 / ((q : ℝ) * h) ^ 2 * (2 + 1) / 3 =
      t' ^ 2 / ((q : ℝ) * h) ^ 2 by ring]
    exact div_self (by positivity)
  -- the marginals agree
  have hmarg : ∀ M : ℕ, ∑ r, w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) =
      (q : ℝ) ^ 1 * C * K' * a' ^ M * (linePoly j' (a' ^ 2)).eval (M : ℝ) := by
    intro M
    have h1 := hsub M
    have h2 : ∑' m : Zd 1, ninePointFamily h t (j + 1) (Fin.cons ((q : ℤ) * M) ((q : ℤ) • m)) =
        C * ∑' m : Zd 1, ninePointFamily (q * h) t' (j' + 1) (Fin.cons (M : ℤ) m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [← cons_smul]
      exact hex _
    have h3 : ∑' m : Zd 1, ninePointFamily (q * h) t' (j' + 1) (Fin.cons (M : ℤ) m) =
        lineHelmKernel (q * h) t' (j' + 1) M := by
      have := hcoarseT M
      rw [hratio, one_pow, one_mul] at this
      rw [← this]
      simp [twist, cosWeight]
    rw [h2, h3, lineHelmKernel_eq hqh ht' ha0' ha1' hab''] at h1
    have e : ∀ r, twist (fun i => 2 * π * ((r i : ℕ) : ℝ) / q) (ninePointFamily h t (j + 1))
        ((q : ℤ) * M) = w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) := by
      intro r
      rw [show ((q : ℤ) * M) = ((q * M : ℕ) : ℤ) by push_cast; ring]
      exact htw r (q * M)
    rw [Finset.sum_congr rfl fun r _ => e r] at h1
    rw [h1]
    ring
  -- Step 3 with the residue `r = 0` against the coarse member, the others as the error
  set x := a 0 ^ q with hx
  have hx0 : 0 < x := pow_pos (ha0 0) q
  set p : Polynomial ℝ := Polynomial.C (w 0) *
    (linePoly j (a 0 ^ 2)).comp (Polynomial.C (q : ℝ) * Polynomial.X) with hp
  set p' : Polynomial ℝ := Polynomial.C ((q : ℝ) ^ 1 * C * K') * linePoly j' (a' ^ 2) with hp'
  set E : ℕ → ℝ := fun M => ∑ r ∈ univ.erase 0,
    w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) with hE
  have hpe : ∀ M : ℕ, p.eval (M : ℝ) = w 0 * (linePoly j (a 0 ^ 2)).eval ((q * M : ℕ) : ℝ) := by
    intro M
    simp [hp, Polynomial.eval_comp]
  have hpe' : ∀ M : ℕ, p'.eval (M : ℝ) = (q : ℝ) ^ 1 * C * K' * (linePoly j' (a' ^ 2)).eval
      (M : ℝ) := by
    intro M
    simp [hp']
  have hroots : ∀ r, 0 < a r ^ 2 ∧ a r ^ 2 < 1 := fun r =>
    ⟨pow_pos (ha0 r) 2, by nlinarith [ha0 r, ha1 r]⟩
  have hroot' : 0 < a' ^ 2 ∧ a' ^ 2 < 1 := ⟨pow_pos ha0' 2, by nlinarith⟩
  have key : ∀ M : ℕ, p.eval (M : ℝ) * x ^ M + E M = p'.eval (M : ℝ) * a' ^ M := by
    intro M
    rw [hpe, hpe', hx, ← pow_mul, hE]
    simp only
    have h := hmarg M
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at h
    linear_combination h
  have hδ1 : ∀ M : ℕ, min (w 0) ((q : ℝ) ^ 1 * C * K') ≤ p.eval (M : ℝ) := fun M => by
    rw [hpe]
    have := one_le_linePoly_eval (hroots 0).1 (hroots 0).2 j (q * M)
    exact (min_le_left _ _).trans (by nlinarith [hw0 0])
  have hqk : 0 < (q : ℝ) ^ 1 * C * K' := by positivity
  have hδ2 : ∀ M : ℕ, min (w 0) ((q : ℝ) ^ 1 * C * K') ≤ p'.eval (M : ℝ) := fun M => by
    rw [hpe']
    have := one_le_linePoly_eval hroot'.1 hroot'.2 j' M
    exact (min_le_right _ _).trans (by nlinarith)
  have hEt : Tendsto (fun M => E M / x ^ M) atTop (𝓝 0) := by
    have hterm : ∀ r ∈ univ.erase (0 : Fin 1 → Fin q), Tendsto (fun M : ℕ => w r *
        (((linePoly j (a r ^ 2)).comp (Polynomial.C (q : ℝ) * Polynomial.X)).eval (M : ℝ) *
          ((a r / a 0) ^ q) ^ M)) atTop (𝓝 0) := by
      intro r hr
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have hρ0 : 0 ≤ (a r / a 0) ^ q := pow_nonneg (div_nonneg (ha0 r).le (ha0 0).le) q
      have hρ1 : (a r / a 0) ^ q < 1 :=
        pow_lt_one₀ (div_nonneg (ha0 r).le (ha0 0).le) ((div_lt_one (ha0 0)).2 (hlt r hr0))
          (by omega)
      simpa only [mul_zero] using (poly_mul_geom_tendsto ((linePoly j (a r ^ 2)).comp
        (Polynomial.C (q : ℝ) * Polynomial.X)) hρ0 hρ1).const_mul (w r)
    have := tendsto_finsetSum _ hterm
    simp only [Finset.sum_const_zero] at this
    refine this.congr fun M => ?_
    rw [hE]
    simp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0 : a 0 ≠ 0 := (ha0 0).ne'
    rw [hx, Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← pow_mul, ← pow_mul, div_pow]
    push_cast
    field_simp
  obtain ⟨-, -, hE0⟩ := one_ratio hx0 ha0' p p' hδ1 hδ2 (lt_min (hw0 0) hqk) E hEt key
  -- but the terms `r ≠ 0` are positive
  have hpos : 0 < E 0 := by
    rw [hE]
    simp only
    have hne : (univ.erase (0 : Fin 1 → Fin q)).Nonempty := by
      refine ⟨fun _ => ⟨1, by omega⟩, Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_univ _⟩⟩
      have := congrFun h0 ⟨0, by omega⟩
      simp [Fin.ext_iff] at this
    refine Finset.sum_pos (fun r _ => ?_) hne
    have := one_le_linePoly_eval (hroots r).1 (hroots r).2 j (q * 0)
    have := hw0 r
    have := pow_pos (ha0 r) (q * 0)
    positivity
  linarith [hE0 0]

end Pyramids
