/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.TransferClose
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# `prop:subsampling-discrepancy`: the sup-norm clauses

Blueprint: `blueprint/src/parts/07-computation.tex`, `prop:subsampling-discrepancy`. Phase 5,
wave 3b. This file holds clause (1) and what the lower bounds share;
`Computation/SubsamplingLower.lean` holds clause (2) and the lower bound of clause (4). The bounds
in total variation, clause (3) and the upper bound of clause (4), are not formalized.

**The route.** Every transfer is real: `Ŝ = (m(Θ/q) + a(Θ))/(1 + a(0))`
(`lem:subsampling-alias`), and the coarse member of range `t'` has transfer `x/(x + D̃(Θ))`,
`x = (qh/t')²`, as `D̃` does not depend on the step (`subsTildeD_indep`).

* Clause (1) is the proof of record: `|Ŝ - m(Θ/q)| ≤ max(a(Θ), a(0)) ≤ ρ²𝐘_q`, and
  `m(Θ/q) - κ̂'_t = ρ²W/((ρ² + D̃(Θ/q))(q²ρ² + D̃(Θ)))` with `|W| ≤ |Θ|⁴/12`.
* Clause (2), index `1`: no expansion with `O`-terms is formed. The members are tested at the
  points `Θ = ρ_q w e`, `e = (1, 1)` for the five-point and `e = (1, 0)` for the nine-point
  stencil, where `D̃(Θ) = c_e g(ρ_q w)`, `c_e = 2, 1`. A member closer than `ξ_qρ²` at `w = 1` has
  `x ≤ ρ_q²(1 + η₀ρ²)` with an explicit `η₀`; at a large fixed `w` the difference is then at least
  `(ξ_q - ε)ρ²`, by one-sided bounds with explicit constants.
* Clause (2), index `γ' ≥ 2`: the two points `(ρ_q, 0)` and `(2ρ_q, 0)`. The comparison of the
  member at the two points is the convexity inequality `(1 + cu)^β ≥ 1 + c((1 + u)^β - 1)`,
  `β = γ'/2 ≥ 1`, `c ≥ 1` (`Real.convexOn_rpow`), in place of the concavity of `log(4eˣ - 3)`.
* Clause (4), the lower bound: the same two points. A member within `cρ²` of `S_γ` at both has
  `g(jρ_q)/x` within `(q² - 1)ρ²/10` of `g(jρ)/ρ²`, `j = 1, 2`, and eliminating the range `x`
  bounds `g(2ρ)g(ρ_q) - g(ρ)g(2ρ_q)` by `q²(q² - 1)ρ⁶/2`, against its Taylor bound
  `q²(q² - 1)ρ⁶ - q⁶ρ⁸` from below.
-/

namespace Pyramids

open MeasureTheory Set Filter Asymptotics

open scoped Topology ENNReal

/-! ## The transfers -/

/-- `D̃` does not depend on the step `h`. -/
theorem subsTildeD_indep (s : PlaneStencil) {h h' : ℝ} (hh : h ≠ 0) (hh' : h' ≠ 0)
    (θ : Fin 2 → ℝ) : subsTildeD s h θ = subsTildeD s h' θ := by
  cases s
  · rw [subsTildeD_five hh, subsTildeD_five hh']
  · rw [subsTildeD_nine hh, subsTildeD_nine hh']

/-- **The transfer of the coarse member of range `t'`** is `x/(x + D̃(Θ))`, `x = (qh/t')²`. -/
theorem gridFourier_coarseMember (s : PlaneStencil) {h t' : ℝ} (hh : 0 < h) (ht' : 0 < t')
    {q : ℕ} (hq : 0 < q) (Θ : Fin 2 → ℝ) :
    gridFourier (coarseMember s h q t') Θ =
      (((q * h / t') ^ 2 / ((q * h / t') ^ 2 + subsTildeD s h Θ) : ℝ) : ℂ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqh : 0 < (q : ℝ) * h := by positivity
  rw [coarseMember, gridFourier_stencilKernel s hqh ht', subsTransfer_eq,
    subsTildeD_indep s hqh.ne' hh.ne']

/-- The transfer of the coarse member's convolution power. -/
theorem gridFourier_kpow_coarseMember (s : PlaneStencil) {h t' : ℝ} (hh : 0 < h) (ht' : 0 < t')
    {q : ℕ} (hq : 0 < q) (γ : ℕ) (Θ : Fin 2 → ℝ) :
    gridFourier (kpow (coarseMember s h q t') γ) Θ =
      ((((q * h / t') ^ 2 / ((q * h / t') ^ 2 + subsTildeD s h Θ)) ^ γ : ℝ) : ℂ) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hqh : 0 < (q : ℝ) * h := by positivity
  rw [gridFourier_kpow (by rw [coarseMember]; exact summable_stencilKernel s hqh ht'),
    gridFourier_coarseMember s hh ht' hq]
  push_cast
  rfl

/-- The real transfer of `S_γ`. -/
noncomputable def subsSRe (s : PlaneStencil) (h t : ℝ) (q γ : ℕ) (Θ : Fin 2 → ℝ) : ℝ :=
  (subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ + aliasSum s h t q γ Θ) / (1 + aliasSum s h t q γ 0)

theorem gridFourier_subsS (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) (Θ : Fin 2 → ℝ) :
    gridFourier (subsS s h t q) Θ = (subsSRe s h t q 1 Θ : ℂ) := by
  rw [(subsampling_alias_renorm s hh ht hq).1 Θ, subsSRe, pow_one]

theorem gridFourier_subsSPow (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {γ : ℕ} (hγ : 1 ≤ γ) (Θ : Fin 2 → ℝ) :
    gridFourier (subsSPow s h t q γ) Θ = (subsSRe s h t q γ Θ : ℂ) := by
  rw [(subsampling_alias_renorm s hh ht hq).2.1 γ hγ Θ, subsSRe]

/-! ## The alias sum -/

theorem aliasSum_nonneg (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (q γ : ℕ)
    (Θ : Fin 2 → ℝ) : 0 ≤ aliasSum s h t q γ Θ :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (subsTransfer_pos hh ht _).le _

/-- `a(Θ) ≤ ρ²𝐘_q` on `Π`. -/
theorem aliasSum_one_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    aliasSum s h t q 1 Θ ≤ (h / t) ^ 2 * (subsYq s h q).toReal := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hY := (subsampling_symbol_bounds_1 s hh hq).2.2.2
  have hD : ∀ r ∈ (aliasReps q).erase 0, 0 < subsTildeD s h (aliasPt q Θ r) := fun r hr =>
    lt_of_lt_of_le (by positivity) (subsTildeD_aliasPt_ge s hh.ne' hq0 hΘ hr)
  have h1 : ∑ r ∈ (aliasReps q).erase 0, 1 / subsTildeD s h (aliasPt q Θ r) ≤
      (subsYq s h q).toReal := by
    rw [← ENNReal.ofReal_le_iff_le_toReal hY.ne, ENNReal.ofReal_sum_of_nonneg
      fun r hr => (one_div_pos.2 (hD r hr)).le]
    exact le_iSup₂ (f := fun Θ (_ : Θ ∈ phaseBox) => ∑ r ∈ (aliasReps q).erase 0,
      ENNReal.ofReal (1 / subsTildeD s h (aliasPt q Θ r))) Θ hΘ
  calc aliasSum s h t q 1 Θ
      ≤ ∑ r ∈ (aliasReps q).erase 0, (h / t) ^ 2 * (1 / subsTildeD s h (aliasPt q Θ r)) := by
        refine Finset.sum_le_sum fun r hr => ?_
        rw [pow_one, mul_one_div]
        exact subsTransfer_le_of_le hh ht (hD r hr) le_rfl
    _ = (h / t) ^ 2 * ∑ r ∈ (aliasReps q).erase 0, 1 / subsTildeD s h (aliasPt q Θ r) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)

/-- `|(m + a)/(1 + a₀) - m| ≤ max(a, a₀)` for `0 ≤ m ≤ 1` and `a, a₀ ≥ 0`. -/
theorem renorm_sub_le {m a a0 : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ha : 0 ≤ a) (ha0 : 0 ≤ a0) :
    |(m + a) / (1 + a0) - m| ≤ max a a0 := by
  have e : (m + a) / (1 + a0) - m = (a - a0 * m) / (1 + a0) := by field_simp; ring
  have h1 : |a - a0 * m| ≤ max a a0 := by
    rw [abs_le]
    constructor
    · have : a0 * m ≤ a0 := by nlinarith
      linarith [le_max_right a a0]
    · have : 0 ≤ a0 * m := by positivity
      linarith [le_max_left a a0]
  rw [e, abs_div, abs_of_pos (by linarith : 0 < 1 + a0)]
  calc |a - a0 * m| / (1 + a0) ≤ |a - a0 * m| / 1 :=
        div_le_div_of_nonneg_left (abs_nonneg _) one_pos (by linarith)
    _ ≤ max a a0 := by rw [div_one]; exact h1

/-- **The first estimate of clause (1)**: `|Ŝ(Θ) - m(Θ/q)| ≤ ρ²𝐘_q` on `Π`. -/
theorem subsSRe_one_sub_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |subsSRe s h t q 1 Θ - subsTransfer s h t ((q : ℝ)⁻¹ • Θ)| ≤
      (h / t) ^ 2 * (subsYq s h q).toReal := by
  rw [subsSRe, pow_one]
  exact (renorm_sub_le (subsTransfer_pos hh ht _).le (subsTransfer_le_one hh ht _)
    (aliasSum_nonneg s hh ht q 1 Θ) (aliasSum_nonneg s hh ht q 1 0)).trans
      (max_le (aliasSum_one_le s hh ht hq hΘ) (aliasSum_one_le s hh ht hq zero_mem_phaseBox))

theorem subsC2_pos (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) : 0 < subsC2 s h := by
  have hπ := Real.pi_pos
  cases s
  · rw [subsC2_five hh]; positivity
  · rw [subsC2_nine hh]; positivity

/-- **The second estimate of clause (1)**:
`|m(Θ/q) - κ̂'_t(Θ)| ≤ ρ²q²/(12c₂²)` on `Π`. -/
theorem transfer_sub_coarse_le (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {ρ : ℝ} (hρ : 0 < ρ)
    {q : ℕ} (hq : 2 ≤ q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |ρ ^ 2 / (ρ ^ 2 + subsTildeD s h ((q : ℝ)⁻¹ • Θ)) -
        (q * ρ) ^ 2 / ((q * ρ) ^ 2 + subsTildeD s h Θ)| ≤
      ρ ^ 2 * ((q : ℝ) ^ 2 / (12 * subsC2 s h ^ 2)) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  have hc := subsC2_pos s hh.ne'
  set c := subsC2 s h
  have hB : 0 ≤ ρ ^ 2 * ((q : ℝ) ^ 2 / (12 * c ^ 2)) := by positivity
  by_cases hΘ0 : Θ = 0
  · subst hΘ0
    rw [smul_zero, subsTildeD_zero s hh.ne', add_zero, add_zero, div_self (by positivity),
      div_self (by positivity), sub_self, abs_zero]
    exact hB
  set N := Θ 0 ^ 2 + Θ 1 ^ 2 with hN
  have hNpos : 0 < N := normSq_pos_of_ne_zero hΘ0
  set D1 := subsTildeD s h ((q : ℝ)⁻¹ • Θ) with hD1
  set D2 := subsTildeD s h Θ with hD2
  have hNq : ((q : ℝ)⁻¹ • Θ) 0 ^ 2 + ((q : ℝ)⁻¹ • Θ) 1 ^ 2 = N / (q : ℝ) ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, hN]; field_simp
  have hlow := (subsampling_symbol_bounds_1 s hh hq).2.2.1
  have l1 : c * (N / (q : ℝ) ^ 2) ≤ D1 := by
    have := hlow _ (smul_mem_phaseBox hq0 hΘ)
    rwa [hNq] at this
  have l2 : c * N ≤ D2 := hlow Θ hΘ
  obtain ⟨t1a, t1b⟩ := subsampling_symbol_bounds_2 s hh ((q : ℝ)⁻¹ • Θ)
  obtain ⟨t2a, t2b⟩ := subsampling_symbol_bounds_2 s hh Θ
  rw [hNq] at t1a t1b
  have hD1pos : 0 < D1 := lt_of_lt_of_le (by positivity) l1
  have hD2pos : 0 < D2 := lt_of_lt_of_le (by positivity) l2
  -- `W := D̃(Θ) - q²D̃(Θ/q)`
  have hW : |D2 - (q : ℝ) ^ 2 * D1| ≤ N ^ 2 / 12 := by
    have e1 : (q : ℝ) ^ 2 * (N / (q : ℝ) ^ 2 - D1) ≤ N ^ 2 / 12 := by
      have h1 := mul_le_mul_of_nonneg_left t1b (sq_nonneg (q : ℝ))
      have e : (q : ℝ) ^ 2 * ((N / (q : ℝ) ^ 2) ^ 2 / 12) = N ^ 2 / 12 / (q : ℝ) ^ 2 := by
        field_simp
      rw [e] at h1
      exact h1.trans (div_le_self (by positivity) (by nlinarith))
    have e0 : 0 ≤ (q : ℝ) ^ 2 * (N / (q : ℝ) ^ 2 - D1) := by positivity
    have e2 : (q : ℝ) ^ 2 * (N / (q : ℝ) ^ 2 - D1) = N - (q : ℝ) ^ 2 * D1 := by field_simp
    rw [abs_le]
    constructor <;> linarith
  have e : ρ ^ 2 / (ρ ^ 2 + D1) - (q * ρ) ^ 2 / ((q * ρ) ^ 2 + D2) =
      ρ ^ 2 * (D2 - (q : ℝ) ^ 2 * D1) / ((ρ ^ 2 + D1) * ((q * ρ) ^ 2 + D2)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos (by positivity : 0 < ρ ^ 2),
    abs_of_pos (by positivity : 0 < (ρ ^ 2 + D1) * ((q * ρ) ^ 2 + D2)), mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg ρ)
  have hden : c * (N / (q : ℝ) ^ 2) * (c * N) ≤ (ρ ^ 2 + D1) * ((q * ρ) ^ 2 + D2) := by
    refine mul_le_mul (by nlinarith [sq_nonneg ρ]) (by nlinarith [sq_nonneg (q * ρ)])
      (by positivity) (by positivity)
  calc |D2 - (q : ℝ) ^ 2 * D1| / ((ρ ^ 2 + D1) * ((q * ρ) ^ 2 + D2))
      ≤ (N ^ 2 / 12) / (c * (N / (q : ℝ) ^ 2) * (c * N)) :=
        div_le_div₀ (by positivity) hW (by positivity) hden
    _ = (q : ℝ) ^ 2 / (12 * c ^ 2) := by field_simp

/-- `h/(h/ρ) = ρ`. -/
theorem div_div_self_pos {h ρ : ℝ} (hh : 0 < h) : h / (h / ρ) = ρ := by
  field_simp

/-- **`prop:subsampling-discrepancy`(1).** `|Ŝ(Θ) - κ̂'_t(Θ)| ≤ ρ²(𝐘_q + q²/(12c₂²))` on `Π`. -/
theorem subsampling_discrepancy_1 (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {q : ℕ} (hq : 2 ≤ q) :
    ∀ Θ ∈ phaseBox,
      ‖gridFourier (subsS s h t q) Θ - gridFourier (coarseMember s h q t) Θ‖ ≤
        (h / t) ^ 2 * ((subsYq s h q).toReal + (q : ℝ) ^ 2 / (12 * subsC2 s h ^ 2)) := by
  intro Θ hΘ
  have hq0 : 0 < q := by omega
  rw [gridFourier_subsS s hh ht hq, gridFourier_coarseMember s hh ht hq0, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  have h1 := subsSRe_one_sub_le s hh ht hq hΘ
  have h2 := transfer_sub_coarse_le s hh (div_pos hh ht) hq hΘ
  rw [← subsTransfer_eq, show (q : ℝ) * (h / t) = q * h / t by ring] at h2
  calc |subsSRe s h t q 1 Θ - (q * h / t) ^ 2 / ((q * h / t) ^ 2 + subsTildeD s h Θ)|
      ≤ |subsSRe s h t q 1 Θ - subsTransfer s h t ((q : ℝ)⁻¹ • Θ)| +
        |subsTransfer s h t ((q : ℝ)⁻¹ • Θ) -
          (q * h / t) ^ 2 / ((q * h / t) ^ 2 + subsTildeD s h Θ)| := abs_sub_le _ _ _
    _ ≤ _ := by rw [mul_add]; exact add_le_add h1 h2

/-! ## The alias sum near `0` -/

/-- The constant of the increment of `a`. -/
noncomputable def aliasIncC (q : ℕ) : ℝ := 1 / aliasC q ^ 2 + 8 / aliasC q ^ 3

theorem aliasIncC_nonneg {q : ℕ} (hq : 0 < q) : 0 ≤ aliasIncC q := by
  have := aliasC_pos hq
  unfold aliasIncC; positivity

/-- **The increment of `a`**: `|a(Θ) - a(0)| ≤ Cρ²|Θ|²` on `Π`, `a` being even. -/
theorem aliasSum_one_sub_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |aliasSum s h t q 1 Θ - aliasSum s h t q 1 0| ≤
      (h / t) ^ 2 * aliasIncC q * (Θ 0 ^ 2 + Θ 1 ^ 2) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  set c := aliasC q with hcdef
  have hc := aliasC_pos (q := q) hq0
  have hr : 0 < (h / t) ^ 2 := by positivity
  have heven := (subsampling_alias_renorm s hh ht hq).2.2.2 1 le_rfl Θ
  set v : Fin 2 → ℝ := (q : ℝ)⁻¹ • Θ with hv
  have e : aliasSum s h t q 1 Θ - aliasSum s h t q 1 0 = 1 / 2 * ∑ r ∈ (aliasReps q).erase 0,
      (subsTransfer s h t (aliasPt q 0 r + v) + subsTransfer s h t (aliasPt q 0 r - v) -
        2 * subsTransfer s h t (aliasPt q 0 r)) := by
    have h1 : aliasSum s h t q 1 Θ - aliasSum s h t q 1 0 =
        1 / 2 * (aliasSum s h t q 1 Θ + aliasSum s h t q 1 (-Θ) - 2 * aliasSum s h t q 1 0) := by
      rw [heven]; ring
    rw [h1]
    congr 1
    simp only [aliasSum, pow_one]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [aliasPt_eq_add q Θ r, aliasPt_neg_eq_sub q Θ r]
  have hV : v 0 ^ 2 + v 1 ^ 2 = (Θ 0 ^ 2 + Θ 1 ^ 2) / (q : ℝ) ^ 2 := by
    simp only [hv, Pi.smul_apply, smul_eq_mul]; field_simp
  have hterm : ∀ r ∈ (aliasReps q).erase 0,
      |subsTransfer s h t (aliasPt q 0 r + v) + subsTransfer s h t (aliasPt q 0 r - v) -
        2 * subsTransfer s h t (aliasPt q 0 r)| ≤
        (h / t) ^ 2 * ((2 / c ^ 2 + 16 / c ^ 3) * (v 0 ^ 2 + v 1 ^ 2)) := by
    intro r hr'
    have h0 := subsTildeD_aliasPt_ge s hh.ne' hq0 zero_mem_phaseBox hr'
    have hp := subsTildeD_aliasPt_ge s hh.ne' hq0 hΘ hr'
    have hm := subsTildeD_aliasPt_ge s hh.ne' hq0 (neg_mem_phaseBox hΘ) hr'
    rw [aliasPt_eq_add q Θ r] at hp
    rw [aliasPt_neg_eq_sub q Θ r] at hm
    set x := aliasPt q 0 r
    have hf := frac_second_diff_le hr hc hp hm h0
    have d2 := subsTildeD_second_diff_le s hh.ne' x v
    have d1p := subsTildeD_first_diff_le s hh.ne' x v
    have d1m := subsTildeD_first_diff_le s hh.ne' x (-v)
    rw [← sub_eq_add_neg] at d1m
    simp only [Pi.neg_apply, abs_neg] at d1m
    have hA : 0 ≤ |v 0| + |v 1| := by positivity
    have hsq : (|v 0| + |v 1|) ^ 2 ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) := by
      nlinarith [sq_nonneg (|v 0| - |v 1|), sq_abs (v 0), sq_abs (v 1)]
    have hprod : |subsTildeD s h (x + v) - subsTildeD s h x| *
        |subsTildeD s h (x - v) - subsTildeD s h x| ≤ 8 * (v 0 ^ 2 + v 1 ^ 2) := by
      calc _ ≤ 2 * (|v 0| + |v 1|) * (2 * (|v 0| + |v 1|)) :=
            mul_le_mul d1p d1m (abs_nonneg _) (by positivity)
        _ = 4 * (|v 0| + |v 1|) ^ 2 := by ring
        _ ≤ _ := by linarith
    simp only [subsTransfer_eq]
    refine hf.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    have e1 : |subsTildeD s h (x + v) + subsTildeD s h (x - v) - 2 * subsTildeD s h x| / c ^ 2 ≤
        2 * (v 0 ^ 2 + v 1 ^ 2) / c ^ 2 := div_le_div_of_nonneg_right d2 (by positivity)
    have e2 : 2 * (|subsTildeD s h (x + v) - subsTildeD s h x| *
        |subsTildeD s h (x - v) - subsTildeD s h x|) / c ^ 3 ≤
        2 * (8 * (v 0 ^ 2 + v 1 ^ 2)) / c ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ 2 * (v 0 ^ 2 + v 1 ^ 2) / c ^ 2 + 2 * (8 * (v 0 ^ 2 + v 1 ^ 2)) / c ^ 3 :=
          add_le_add e1 e2
      _ = _ := by ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hN : 0 ≤ v 0 ^ 2 + v 1 ^ 2 := by positivity
  calc 1 / 2 * |∑ r ∈ (aliasReps q).erase 0, (subsTransfer s h t (aliasPt q 0 r + v) +
        subsTransfer s h t (aliasPt q 0 r - v) - 2 * subsTransfer s h t (aliasPt q 0 r))|
      ≤ 1 / 2 * ∑ r ∈ (aliasReps q).erase 0,
          (h / t) ^ 2 * ((2 / c ^ 2 + 16 / c ^ 3) * (v 0 ^ 2 + v 1 ^ 2)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 1 / 2 * ((((aliasReps q).erase 0).card : ℝ) *
          ((h / t) ^ 2 * ((2 / c ^ 2 + 16 / c ^ 3) * (v 0 ^ 2 + v 1 ^ 2)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 2 * ((q : ℝ) ^ 2 *
          ((h / t) ^ 2 * ((2 / c ^ 2 + 16 / c ^ 3) * (v 0 ^ 2 + v 1 ^ 2)))) := by
        gcongr; exact card_aliasReps_erase_le q
    _ = (h / t) ^ 2 * aliasIncC q * (Θ 0 ^ 2 + Θ 1 ^ 2) := by
        rw [hV, aliasIncC, ← hcdef]; field_simp; ring

theorem card_aliasReps_erase {q : ℕ} (hq : 0 < q) :
    (((aliasReps q).erase 0).card : ℝ) = (q : ℝ) ^ 2 - 1 := by
  rw [← card_aliasReps, ← Finset.card_erase_add_one (zero_mem_aliasReps hq)]
  push_cast; ring

/-- `a(0) ≤ ρ²Y_0`. -/
theorem aliasSum_one_zero_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 0 < q) : aliasSum s h t q 1 0 ≤ (h / t) ^ 2 * subsY0 s h q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  rw [aliasSum, subsY0, Finset.mul_sum]
  refine Finset.sum_le_sum fun r hr => ?_
  have hD : 0 < subsTildeD s h (aliasPt q 0 r) :=
    lt_of_lt_of_le (by positivity) (subsTildeD_aliasPt_ge s hh.ne' hq zero_mem_phaseBox hr)
  rw [pow_one, mul_one_div]
  exact subsTransfer_le_of_le hh ht hD le_rfl

/-- `a(0) ≥ ρ²Y_0 - q²ρ⁴/c²`, `c` the constant of the alias points. -/
theorem aliasSum_one_zero_ge (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 0 < q) :
    (h / t) ^ 2 * subsY0 s h q - (h / t) ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) ≤
      aliasSum s h t q 1 0 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hc := aliasC_pos (q := q) hq
  have hr : 0 < (h / t) ^ 2 := by positivity
  have hterm : ∀ r ∈ (aliasReps q).erase 0, (h / t) ^ 2 * (1 / subsTildeD s h (aliasPt q 0 r)) -
      (h / t) ^ 4 / aliasC q ^ 2 ≤ subsTransfer s h t (aliasPt q 0 r) ^ 1 := by
    intro r hr'
    have hD := subsTildeD_aliasPt_ge s hh.ne' hq zero_mem_phaseBox hr'
    rw [← aliasC] at hD
    set D := subsTildeD s h (aliasPt q 0 r)
    have hDpos : 0 < D := lt_of_lt_of_le hc hD
    rw [pow_one, subsTransfer_eq]
    have e : (h / t) ^ 2 * (1 / D) - (h / t) ^ 2 / ((h / t) ^ 2 + D) =
        (h / t) ^ 4 / (D * ((h / t) ^ 2 + D)) := by field_simp; ring
    have : (h / t) ^ 4 / (D * ((h / t) ^ 2 + D)) ≤ (h / t) ^ 4 / aliasC q ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
    linarith
  calc _ = (h / t) ^ 2 * subsY0 s h q -
        (((aliasReps q).erase 0).card : ℝ) * ((h / t) ^ 4 / aliasC q ^ 2) +
        ((((aliasReps q).erase 0).card : ℝ) - (q : ℝ) ^ 2) * ((h / t) ^ 4 / aliasC q ^ 2) := by
        ring
    _ ≤ (h / t) ^ 2 * subsY0 s h q -
        (((aliasReps q).erase 0).card : ℝ) * ((h / t) ^ 4 / aliasC q ^ 2) + 0 := by
        gcongr
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [card_aliasReps_erase_le q])
          (by positivity)
    _ = ∑ r ∈ (aliasReps q).erase 0, ((h / t) ^ 2 * (1 / subsTildeD s h (aliasPt q 0 r)) -
          (h / t) ^ 4 / aliasC q ^ 2) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, subsY0, Finset.mul_sum,
          add_zero]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- `a_γ(Θ) ≤ q²(ρ²/c)^γ` on `Π`. -/
theorem aliasSum_le_pow (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 0 < q) (γ : ℕ) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    aliasSum s h t q γ Θ ≤ (q : ℝ) ^ 2 * ((h / t) ^ 2 / aliasC q) ^ γ := by
  have hc := aliasC_pos (q := q) hq
  calc aliasSum s h t q γ Θ ≤ ∑ _r ∈ (aliasReps q).erase 0, ((h / t) ^ 2 / aliasC q) ^ γ := by
        refine Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (subsTransfer_pos hh ht _).le ?_ γ
        exact subsTransfer_le_of_le hh ht hc (subsTildeD_aliasPt_ge s hh.ne' hq hΘ hr)
    _ = (((aliasReps q).erase 0).card : ℝ) * ((h / t) ^ 2 / aliasC q) ^ γ := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_aliasReps_erase_le q) (by positivity)

/-! ## The test points -/

/-- The test point of the stencil: on the diagonal for the five-point, on the axis for the
nine-point stencil. -/
noncomputable def testPt : PlaneStencil → ℝ → Fin 2 → ℝ
  | .five, y => ![y, y]
  | .nine, y => ![y, 0]

/-- `D̃(testPt y) = c_e g(y)` and `|testPt y|² = c_e y²`. -/
noncomputable def testC : PlaneStencil → ℝ
  | .five => 2
  | .nine => 1

theorem testC_pos (s : PlaneStencil) : 0 < testC s := by cases s <;> simp [testC]

theorem one_le_testC (s : PlaneStencil) : 1 ≤ testC s := by cases s <;> simp [testC]

theorem gcos_zero : gcos 0 = 0 := by simp [gcos]

theorem subsTildeD_testPt (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (y : ℝ) :
    subsTildeD s h (testPt s y) = testC s * gcos y := by
  cases s
  · rw [subsTildeD_five hh]; simp only [testPt, testC, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · rw [subsTildeD_nine_weights hh]
    simp only [testPt, testC, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero,
      gcos_zero]
    ring

theorem smul_testPt (s : PlaneStencil) (a y : ℝ) : a • testPt s y = testPt s (a * y) := by
  cases s <;> funext i <;> fin_cases i <;> simp [testPt]

theorem testPt_normSq (s : PlaneStencil) (y : ℝ) :
    testPt s y 0 ^ 2 + testPt s y 1 ^ 2 = testC s * y ^ 2 := by
  cases s
  · simp [testPt, testC]; ring
  · simp [testPt, testC]

theorem testPt_mem_phaseBox (s : PlaneStencil) {y : ℝ} (hy : |y| ≤ Real.pi) :
    testPt s y ∈ phaseBox := by
  have hy' := abs_le.1 hy
  intro i _
  cases s <;> fin_cases i <;>
    first | simpa [testPt] using hy' | simpa [testPt] using Real.pi_pos.le

/-- The axis point `(y, 0)`, where `D̃ = g(y)` for both stencils. -/
theorem subsTildeD_axis (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (y : ℝ) :
    subsTildeD s h ![y, 0] = gcos y := by
  cases s
  · rw [subsTildeD_five hh]; simp [gcos_zero]
  · rw [subsTildeD_nine_weights hh]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, sub_zero, gcos_zero]
    ring

theorem smul_axis (a y : ℝ) : a • (![y, 0] : Fin 2 → ℝ) = ![a * y, 0] := by
  funext i; fin_cases i <;> simp

theorem axis_mem_phaseBox {y : ℝ} (hy : |y| ≤ Real.pi) : (![y, 0] : Fin 2 → ℝ) ∈ phaseBox := by
  have hy' := abs_le.1 hy
  intro i _
  fin_cases i <;> first | simpa using hy' | simpa using Real.pi_pos.le

/-- `D̃ ≤ 8`. -/
theorem subsTildeD_le_eight (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD s h θ ≤ 8 := by
  have a0 := Real.neg_one_le_cos (θ 0)
  have a1 := Real.neg_one_le_cos (θ 1)
  have b0 := Real.cos_le_one (θ 0)
  have b1 := Real.cos_le_one (θ 1)
  cases s
  · rw [subsTildeD_five hh]; unfold gcos; linarith
  · rw [subsTildeD_nine hh]; nlinarith

theorem subsFloor_eq (s : PlaneStencil) (h : ℝ) (q : ℕ) :
    subsFloor s h q = subsY0 s h q - ((q : ℝ) ^ 2 - 1) / (12 * testC s) := by
  cases s <;> simp only [subsFloor, testC] <;> ring

/-- `Y_0 ≥ (q² - 1)/8`. -/
theorem subsY0_ge (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 0 < q) :
    ((q : ℝ) ^ 2 - 1) / 8 ≤ subsY0 s h q := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  calc ((q : ℝ) ^ 2 - 1) / 8 = ∑ _r ∈ (aliasReps q).erase 0, (1 / 8 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_aliasReps_erase hq]; ring
    _ ≤ _ := by
        refine Finset.sum_le_sum fun r hr => ?_
        have hD : 0 < subsTildeD s h (aliasPt q 0 r) := lt_of_lt_of_le (by positivity)
          (subsTildeD_aliasPt_ge s hh.ne' hq zero_mem_phaseBox hr)
        exact one_div_le_one_div_of_le hD (subsTildeD_le_eight s hh.ne' _)

/-- **The floor is positive.** -/
theorem subsFloor_pos (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) :
    0 < subsFloor s h q := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hY := subsY0_ge s hh (show 0 < q by omega)
  have hQ : 0 < (q : ℝ) ^ 2 - 1 := by nlinarith
  cases s <;> simp only [subsFloor] <;> linarith

end Pyramids
