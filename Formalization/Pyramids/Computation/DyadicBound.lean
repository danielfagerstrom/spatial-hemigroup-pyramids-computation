/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Computation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# `lem:dyadic-coefficient-bound`: a dyadic bound for Fourier coefficients

Blueprint: `blueprint/src/parts/07-computation.tex`, `lem:dyadic-coefficient-bound`. Phase 5,
wave 1b.

The checked route integrates by parts along a coordinate axis, not along `k/|k|`:

* **On a line** (`norm_integral_line_le`): for `g ∈ C³` vanishing where `|x| > b`, `b < π`, three
  integrations by parts against `e^{-ikx}` on `[-π, π]` have no boundary terms, and
  `|∫ g e^{-ikx}| ≤ 2b sup|g'''|/|k|³` (`norm_integral_pi_le_of_support` integrates the bound
  over the support only).
* **On `Π`** (`integral_phaseBox_eq`): Fubini in either order; the line through `f` along an axis
  is `C³` with third derivative the third partial (`contDiff_slice`). With
  `b := min(2ε, 3) ≤ 2ε`, this gives `|c_f(k)| ≤ Aε²` always and `|c_f(k)| ≤ Aε⁻¹|kᵢ|⁻³` when
  `kᵢ ≠ 0` (`torusCoeff_bounds`), the factor `(2π)⁻² · 16 ≤ 1` absorbed.
* **The sum**: `|c_f(k)| ≤ A m(k_j)`, `j` the larger coordinate, with
  `m(n) = min(ε², ε⁻¹|n|⁻³)`. Summing over the other coordinate gives `(2|n|+1)m(n)`, and
  `(n+1)m(n+1) ≤ 4(1/(1+εn) - 1/(1+ε(n+1)))` telescopes, so `∑_{ℤ²} ≤ 2(ε² + 24) ≤ 120`
  (`dyadicMajorant_bound`). The constant is `C₀ = 120`.
-/

namespace Pyramids

open MeasureTheory Set Complex
open scoped Real

/-- A function on `[-π, π]` bounded by `C` and vanishing where `|x| > b` has integral at most
`2bC`. -/
theorem norm_integral_pi_le_of_support (h : ℝ → ℂ) {b C : ℝ} (hb : 0 ≤ b)
    (hC : ∀ x, ‖h x‖ ≤ C) (hs : ∀ x, b < |x| → h x = 0) :
    ‖∫ x in -π..π, h x‖ ≤ 2 * b * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set G : ℝ → ℝ := (Icc (-b) b).indicator fun _ => C with hGdef
  have hG : ∀ x, ‖h x‖ ≤ G x := by
    intro x
    by_cases hx : |x| ≤ b
    · rw [hGdef, indicator_of_mem (by rw [mem_Icc]; constructor <;> linarith [abs_le.1 hx])]
      exact hC x
    · rw [hs x (not_le.1 hx), norm_zero]
      exact indicator_nonneg (fun _ _ => hC0) x
  have hGi : Integrable G := (continuous_const.integrableOn_Icc).integrable_indicator
    measurableSet_Icc
  calc ‖∫ x in -π..π, h x‖ ≤ ∫ x in -π..π, G x :=
        intervalIntegral.norm_integral_le_of_norm_le (by linarith [Real.pi_pos])
          (Filter.Eventually.of_forall fun x _ => hG x) hGi.intervalIntegrable
    _ = ∫ x in Ioc (-π) π, G x := intervalIntegral.integral_of_le (by linarith [Real.pi_pos])
    _ = (volume.restrict (Ioc (-π) π)).real (Icc (-b) b) * C := by
        rw [hGdef, integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ volume.real (Icc (-b) b) * C := by
        gcongr
        rw [measureReal_restrict_apply measurableSet_Icc]
        exact measureReal_mono inter_subset_left
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    _ = 2 * b * C := by
        rw [Real.volume_real_Icc_of_le (by linarith)]
        ring

theorem norm_cexp_mul_I_int (k : ℤ) (x : ℝ) : ‖cexp (-((k : ℂ) * I) * x)‖ = 1 := by
  rw [show -((k : ℂ) * I) * (x : ℂ) = ((-(k * x) : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- One integration by parts against `e^{cx}` on `[-π, π]`, with vanishing boundary values. -/
theorem integral_mul_cexp_ibp {u u' : ℝ → ℂ} (hu : ∀ x, HasDerivAt u (u' x) x)
    (hu' : Continuous u') (hπ : u π = 0) (hmπ : u (-π) = 0) {c : ℂ} (hc : c ≠ 0) :
    ∫ x in -π..π, u x * cexp (c * x) = -c⁻¹ * ∫ x in -π..π, u' x * cexp (c * x) := by
  have hv : ∀ x : ℝ, HasDerivAt (fun x : ℝ => cexp (c * x) / c) (cexp (c * x)) x := by
    intro x
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) (c * 1) x :=
      (hasDerivAt_id x).ofReal_comp.const_mul c
    have h2 := h1.cexp.div_const c
    rwa [mul_one, mul_div_assoc, div_self hc, mul_one] at h2
  have hcont : Continuous fun x : ℝ => cexp (c * x) := by fun_prop
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun x _ => hu x) (fun x _ => hv x)
    (hu'.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  rw [hπ, hmπ, zero_mul, zero_mul, sub_zero, zero_sub]
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_neg]
  congr 1
  funext x
  ring

/-- **Three integrations by parts on a line**: for `g ∈ C³` vanishing where `|x| > b`, `b < π`,
with `|g'''| ≤ M`, and an integer `k ≠ 0`, `|∫_{-π}^{π} g(x) e^{-ikx} dx| ≤ 2bM/|k|³`. -/
theorem norm_integral_line_le {g : ℝ → ℂ} (hg : ContDiff ℝ 3 g) {b : ℝ} (hb0 : 0 ≤ b)
    (hbπ : b < π) (hs : ∀ x, b < |x| → g x = 0) {M : ℝ}
    (hM : ∀ x, ‖iteratedDeriv 3 g x‖ ≤ M) {k : ℤ} (hk : k ≠ 0) :
    ‖∫ x in -π..π, g x * cexp (-((k : ℂ) * I) * x)‖ ≤ 2 * b * M / |(k : ℝ)| ^ 3 := by
  set c : ℂ := -((k : ℂ) * I) with hcdef
  have hc : c ≠ 0 := by
    rw [hcdef, neg_ne_zero]
    exact mul_ne_zero (by exact_mod_cast hk) I_ne_zero
  have hcn : ‖c‖ = |(k : ℝ)| := by
    rw [hcdef, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast]
  -- the derivatives vanish where `|x| > b`
  have hvan : ∀ j : ℕ, ∀ x, b < |x| → iteratedDeriv j g x = 0 := by
    intro j x hx
    have hopen : IsOpen {y : ℝ | b < |y|} := isOpen_lt continuous_const continuous_abs
    have hev : g =ᶠ[nhds x] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hs y hy
    rw [hev.iteratedDeriv_eq j]
    simp
  have hπabs : b < |π| := by rw [abs_of_pos Real.pi_pos]; exact hbπ
  have hmπabs : b < |-π| := by rw [abs_neg, abs_of_pos Real.pi_pos]; exact hbπ
  have hder : ∀ j : ℕ, j < 3 → ∀ x,
      HasDerivAt (iteratedDeriv j g) (iteratedDeriv (j + 1) g x) x := by
    intro j hj x
    have hd := (hg.differentiable_iteratedDeriv j (by exact_mod_cast hj)).differentiableAt (x := x)
    rw [iteratedDeriv_succ]
    exact hd.hasDerivAt
  have hcont : ∀ j : ℕ, j ≤ 3 → Continuous (iteratedDeriv j g) := fun j hj =>
    hg.continuous_iteratedDeriv j (by exact_mod_cast hj)
  have step : ∀ j : ℕ, j < 3 → ∫ x in -π..π, iteratedDeriv j g x * cexp (c * x) =
      -c⁻¹ * ∫ x in -π..π, iteratedDeriv (j + 1) g x * cexp (c * x) := fun j hj =>
    integral_mul_cexp_ibp (hder j hj) (hcont (j + 1) (by omega)) (hvan j π hπabs)
      (hvan j (-π) hmπabs) hc
  have e3 : ∫ x in -π..π, g x * cexp (c * x) =
      (-c⁻¹) ^ 3 * ∫ x in -π..π, iteratedDeriv 3 g x * cexp (c * x) := by
    have := step 0 (by norm_num)
    rw [iteratedDeriv_zero] at this
    rw [this, step 1 (by norm_num), step 2 (by norm_num)]
    ring
  rw [e3, norm_mul, norm_pow, norm_neg, norm_inv, hcn]
  have hk0 : 0 < |(k : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
  have hbound : ‖∫ x in -π..π, iteratedDeriv 3 g x * cexp (c * x)‖ ≤ 2 * b * M := by
    refine norm_integral_pi_le_of_support _ hb0 (fun x => ?_) (fun x hx => ?_)
    · rw [norm_mul, hcdef, norm_cexp_mul_I_int, mul_one]
      exact hM x
    · rw [hvan 3 x hx, zero_mul]
  calc (|(k : ℝ)|)⁻¹ ^ 3 * ‖∫ x in -π..π, iteratedDeriv 3 g x * cexp (c * x)‖
      ≤ (|(k : ℝ)|)⁻¹ ^ 3 * (2 * b * M) := by gcongr
    _ = 2 * b * M / |(k : ℝ)| ^ 3 := by rw [inv_pow]; ring

/-- The trivial bound on a line. -/
theorem norm_integral_line_le_trivial {g : ℝ → ℂ} {b : ℝ} (hb0 : 0 ≤ b)
    (hs : ∀ x, b < |x| → g x = 0) {M : ℝ} (hM : ∀ x, ‖g x‖ ≤ M) (k : ℤ) :
    ‖∫ x in -π..π, g x * cexp (-((k : ℂ) * I) * x)‖ ≤ 2 * b * M := by
  refine norm_integral_pi_le_of_support _ hb0 (fun x => ?_) (fun x hx => ?_)
  · rw [norm_mul, norm_cexp_mul_I_int, mul_one]
    exact hM x
  · rw [hs x hx, zero_mul]


open MeasureTheory Set Complex
open scoped Real

/-! ## The summation -/

/-- The one-dimensional weight `m(j) = min(ε², ε⁻¹|j|⁻³)`, `m(0) = ε²`. -/
noncomputable def dyadicWeight (ε : ℝ) (j : ℤ) : ℝ :=
  if j = 0 then ε ^ 2 else min (ε ^ 2) (ε⁻¹ / |(j : ℝ)| ^ 3)

/-- The majorant on `ℤ²`: the weight of the larger coordinate. -/
noncomputable def dyadicMajorant (ε : ℝ) (k : Zd 2) : ℝ :=
  if |k 1| ≤ |k 0| then dyadicWeight ε (k 0) else dyadicWeight ε (k 1)

variable {ε : ℝ}

theorem dyadicWeight_nonneg (hε : 0 < ε) (j : ℤ) : 0 ≤ dyadicWeight ε j := by
  unfold dyadicWeight
  split_ifs
  · positivity
  · exact le_min (by positivity) (by positivity)

theorem dyadicWeight_le_sq (j : ℤ) : dyadicWeight ε j ≤ ε ^ 2 := by
  unfold dyadicWeight
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

theorem dyadicWeight_neg (j : ℤ) : dyadicWeight ε (-j) = dyadicWeight ε j := by
  unfold dyadicWeight
  simp

/-- `(n+1) m(n+1) ≤ 4(u(n) - u(n+1))`, `u(n) = 1/(1 + εn)`. -/
theorem succ_mul_dyadicWeight_le (hε : 0 < ε) (n : ℕ) :
    ((n : ℝ) + 1) * dyadicWeight ε ((n : ℤ) + 1) ≤
      4 * (1 / (1 + ε * n) - 1 / (1 + ε * ((n : ℝ) + 1))) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hw : dyadicWeight ε ((n : ℤ) + 1) = min (ε ^ 2) (ε⁻¹ / ((n : ℝ) + 1) ^ 3) := by
    unfold dyadicWeight
    rw [if_neg (by omega)]
    congr 2
    push_cast
    rw [abs_of_pos (by positivity)]
  rw [hw]
  have h1 : 0 < 1 + ε * n := by positivity
  have h2 : 0 < 1 + ε * ((n : ℝ) + 1) := by positivity
  have hrhs : 4 * (1 / (1 + ε * n) - 1 / (1 + ε * ((n : ℝ) + 1))) =
      4 * ε / ((1 + ε * n) * (1 + ε * ((n : ℝ) + 1))) := by
    field_simp
    ring
  rw [hrhs]
  set x := ε * ((n : ℝ) + 1) with hx
  have hx0 : 0 < x := by positivity
  have hle : 1 + ε * n ≤ 1 + x := by rw [hx]; nlinarith
  rw [le_div_iff₀ (by positivity)]
  rcases le_total x 1 with hx1 | hx1
  · calc ((n : ℝ) + 1) * min (ε ^ 2) (ε⁻¹ / ((n : ℝ) + 1) ^ 3) * ((1 + ε * n) * (1 + x))
        ≤ ((n : ℝ) + 1) * ε ^ 2 * ((1 + x) * (1 + x)) := by
          gcongr
          · exact min_le_left _ _
        _ = ε * (x * (1 + x) ^ 2) := by rw [hx]; ring
        _ ≤ ε * 4 := by gcongr; nlinarith
        _ = 4 * ε := by ring
  · have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc ((n : ℝ) + 1) * min (ε ^ 2) (ε⁻¹ / ((n : ℝ) + 1) ^ 3) * ((1 + ε * n) * (1 + x))
        ≤ ((n : ℝ) + 1) * (ε⁻¹ / ((n : ℝ) + 1) ^ 3) * ((1 + x) * (1 + x)) := by
          gcongr
          · exact min_le_right _ _
        _ = ε * ((1 + x) ^ 2 / x ^ 2) := by
          rw [hx]; field_simp
        _ ≤ ε * 4 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        _ = 4 * ε := by ring

/-- `φ(j) := (2|j| + 1) m(j)`. -/
noncomputable def dyadicRow (ε : ℝ) (j : ℤ) : ℝ := (2 * |(j : ℝ)| + 1) * dyadicWeight ε j

theorem dyadicRow_nonneg (hε : 0 < ε) (j : ℤ) : 0 ≤ dyadicRow ε j :=
  mul_nonneg (by positivity) (dyadicWeight_nonneg hε j)

theorem dyadicRow_succ_le (hε : 0 < ε) (n : ℕ) :
    dyadicRow ε ((n : ℤ) + 1) ≤ 12 * (1 / (1 + ε * n) - 1 / (1 + ε * ((n + 1 : ℕ) : ℝ))) := by
  have h := succ_mul_dyadicWeight_le hε n
  have hw := dyadicWeight_nonneg hε ((n : ℤ) + 1)
  unfold dyadicRow
  have : |(((n : ℤ) + 1 : ℤ) : ℝ)| = (n : ℝ) + 1 := by
    push_cast; rw [abs_of_pos (by positivity)]
  rw [this]
  push_cast
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

theorem hasSum_dyadicRow_succ (hε : 0 < ε) :
    Summable (fun n : ℕ => dyadicRow ε ((n : ℤ) + 1)) ∧
      ∑' n : ℕ, dyadicRow ε ((n : ℤ) + 1) ≤ 12 := by
  set u : ℕ → ℝ := fun n => 1 / (1 + ε * n) with hu
  have hu0 : ∀ n, 0 ≤ u n := fun n => by simp only [hu]; positivity
  have hpart : ∀ N, ∑ i ∈ Finset.range N, dyadicRow ε ((i : ℤ) + 1) ≤ 12 := by
    intro N
    calc ∑ i ∈ Finset.range N, dyadicRow ε ((i : ℤ) + 1)
        ≤ ∑ i ∈ Finset.range N, 12 * (u i - u (i + 1)) :=
          Finset.sum_le_sum fun i _ => dyadicRow_succ_le hε i
      _ = 12 * (u 0 - u N) := by rw [← Finset.mul_sum, Finset.sum_range_sub']
      _ ≤ 12 := by
          have : u 0 = 1 := by simp [hu]
          rw [this]
          linarith [hu0 N]
  exact ⟨summable_of_sum_range_le (fun n => dyadicRow_nonneg hε _) hpart,
    Real.tsum_le_of_sum_range_le (fun n => dyadicRow_nonneg hε _) hpart⟩

theorem hasSum_dyadicRow (hε : 0 < ε) (hε6 : ε ≤ 6) :
    Summable (dyadicRow ε) ∧ ∑' j, dyadicRow ε j ≤ 60 := by
  obtain ⟨hs, hle⟩ := hasSum_dyadicRow_succ hε
  set s := ∑' n : ℕ, dyadicRow ε ((n : ℤ) + 1)
  have h0 : dyadicRow ε 0 = ε ^ 2 := by simp [dyadicRow, dyadicWeight]
  have hnat : HasSum (fun n : ℕ => dyadicRow ε n) (ε ^ 2 + s) := by
    have hs' : Summable (fun n : ℕ => dyadicRow ε n) := by
      refine (summable_nat_add_iff 1).1 ?_
      refine hs.congr fun n => ?_
      push_cast; rfl
    have e : ∑' n : ℕ, dyadicRow ε n = ε ^ 2 + s := by
      rw [hs'.tsum_eq_zero_add, Nat.cast_zero, h0]
      congr 1
    exact e ▸ hs'.hasSum
  have hneg : HasSum (fun n : ℕ => dyadicRow ε (-((n : ℤ) + 1))) s := by
    refine hs.hasSum.congr_fun fun n => ?_
    simp only [dyadicRow, dyadicWeight_neg, Int.cast_neg, abs_neg]
  have hall := hnat.of_nat_of_neg_add_one hneg
  refine ⟨hall.summable, ?_⟩
  rw [hall.tsum_eq]
  nlinarith

/-- The rows of the majorant: `∑_{|b| ≤ |a|} m(a) = (2|a| + 1) m(a)`. -/
theorem hasSum_row (a : ℤ) (w : ℝ) :
    HasSum (fun b : ℤ => if |b| ≤ |a| then w else 0) ((2 * |(a : ℝ)| + 1) * w) := by
  have hfin : ∀ b ∉ Finset.Icc (-|a|) |a|, (if |b| ≤ |a| then w else 0) = 0 := by
    intro b hb
    rw [if_neg]
    intro h
    exact hb (Finset.mem_Icc.2 (abs_le.1 h))
  have : HasSum (fun b : ℤ => if |b| ≤ |a| then w else 0) _ := hasSum_sum_of_ne_finset_zero hfin
  convert this using 1
  rw [Finset.sum_congr rfl fun b hb => if_pos (abs_le.2 (Finset.mem_Icc.1 hb)),
    Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
  congr 1
  have : (|a| + 1 - -|a|).toNat = ((2 * |a| + 1 : ℤ)).toNat := by ring_nf
  rw [this]
  have hpos : (0 : ℤ) ≤ 2 * |a| + 1 := by positivity
  rw [show (((2 * |a| + 1 : ℤ)).toNat : ℝ) = (((2 * |a| + 1 : ℤ)).toNat : ℤ) from rfl,
    Int.toNat_of_nonneg hpos]
  push_cast
  ring

theorem hasSum_half (hε : 0 < ε) (hε6 : ε ≤ 6) :
    Summable (fun k : Zd 2 => if |k 1| ≤ |k 0| then dyadicWeight ε (k 0) else 0) ∧
      ∑' k : Zd 2, (if |k 1| ≤ |k 0| then dyadicWeight ε (k 0) else 0) = ∑' j, dyadicRow ε j := by
  obtain ⟨hφ, _⟩ := hasSum_dyadicRow hε hε6
  set H : ℤ × ℤ → ℝ := fun p => if |p.2| ≤ |p.1| then dyadicWeight ε p.1 else 0 with hH
  have hH0 : 0 ≤ H := fun p => by
    simp only [hH]; split_ifs
    · exact dyadicWeight_nonneg hε _
    · exact le_rfl
  have hrow : ∀ a, HasSum (fun b => H (a, b)) (dyadicRow ε a) := fun a => hasSum_row a _
  have hHs : Summable H := (summable_prod_of_nonneg hH0).2
    ⟨fun a => (hrow a).summable, hφ.congr fun a => ((hrow a).tsum_eq).symm⟩
  have htH : ∑' p, H p = ∑' j, dyadicRow ε j := by
    rw [hHs.tsum_prod]
    exact tsum_congr fun a => (hrow a).tsum_eq
  have e : (fun k : Zd 2 => if |k 1| ≤ |k 0| then dyadicWeight ε (k 0) else 0) =
      H ∘ finTwoArrowEquiv ℤ := by
    funext k; simp [hH, finTwoArrowEquiv]
  rw [e]
  refine ⟨(Equiv.summable_iff _).2 hHs, ?_⟩
  change ∑' c, H (finTwoArrowEquiv ℤ c) = _
  rw [Equiv.tsum_eq (finTwoArrowEquiv ℤ) H, htH]

/-- The swap of the two coordinates of `ℤ²`. -/
def zswap : Zd 2 ≃ Zd 2 :=
  (finTwoArrowEquiv ℤ).trans ((Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm)

theorem zswap_apply0 (k : Zd 2) : zswap k 0 = k 1 := rfl
theorem zswap_apply1 (k : Zd 2) : zswap k 1 = k 0 := rfl

/-- Half of the majorant: the weight of the first coordinate where it is the larger. -/
noncomputable def dyadicHalf (ε : ℝ) (k : Zd 2) : ℝ :=
  if |k 1| ≤ |k 0| then dyadicWeight ε (k 0) else 0

theorem dyadicMajorant_bound (hε : 0 < ε) (hε6 : ε ≤ 6) :
    Summable (dyadicMajorant ε) ∧ ∑' k, dyadicMajorant ε k ≤ 120 := by
  obtain ⟨hs1, ht1⟩ := hasSum_half hε hε6
  obtain ⟨_, hφ⟩ := hasSum_dyadicRow hε hε6
  change Summable (dyadicHalf ε) at hs1
  change ∑' k, dyadicHalf ε k = _ at ht1
  have hs2 : Summable (dyadicHalf ε ∘ zswap) := (Equiv.summable_iff zswap).2 hs1
  have ht2 : ∑' k, (dyadicHalf ε ∘ zswap) k = ∑' j, dyadicRow ε j := by
    rw [← ht1]
    exact Equiv.tsum_eq zswap (dyadicHalf ε)
  have hle : ∀ k, dyadicMajorant ε k ≤ dyadicHalf ε k + (dyadicHalf ε ∘ zswap) k := by
    intro k
    rw [Function.comp_apply]
    unfold dyadicMajorant dyadicHalf
    rw [zswap_apply0, zswap_apply1]
    split_ifs with h1 h2 h2
    · linarith [dyadicWeight_nonneg hε (k 1)]
    · linarith
    · linarith [dyadicWeight_nonneg hε (k 0)]
    · exfalso; exact h2 (le_of_lt (not_le.1 h1))
  have hnn : ∀ k, 0 ≤ dyadicMajorant ε k := fun k => by
    unfold dyadicMajorant; split_ifs <;> exact dyadicWeight_nonneg hε _
  have hsum : Summable (dyadicMajorant ε) := Summable.of_nonneg_of_le hnn hle (hs1.add hs2)
  refine ⟨hsum, ?_⟩
  calc ∑' k, dyadicMajorant ε k ≤ ∑' k, (dyadicHalf ε k + (dyadicHalf ε ∘ zswap) k) :=
        hsum.tsum_le_tsum hle (hs1.add hs2)
    _ = 2 * ∑' j, dyadicRow ε j := by rw [hs1.tsum_add hs2, ht2, ht1]; ring
    _ ≤ 120 := by linarith

end Pyramids

namespace Pyramids

open MeasureTheory Set Complex
open scoped Real

/-! ## Slices and Fubini on `Π` -/

/-- A line through a `C³` function on the plane is `C³`, and its third derivative is the third
directional derivative. -/
theorem contDiff_slice {f : (Fin 2 → ℝ) → ℂ} (hf : ContDiff ℝ 3 f) (c v : Fin 2 → ℝ) :
    ContDiff ℝ 3 (fun s : ℝ => f (c + s • v)) ∧
      ∀ s : ℝ, iteratedDeriv 3 (fun s : ℝ => f (c + s • v)) s =
        iteratedFDeriv ℝ 3 f (c + s • v) (fun _ => v) := by
  set L : ℝ →L[ℝ] (Fin 2 → ℝ) := ContinuousLinearMap.toSpanSingleton ℝ v with hL
  have hf' : ContDiff ℝ 3 (fun z => f (c + z)) := hf.comp (contDiff_const.add contDiff_id)
  have heq : (fun s : ℝ => f (c + s • v)) = (fun z => f (c + z)) ∘ L := by
    funext s; simp [hL]
  refine ⟨heq ▸ hf'.comp L.contDiff, fun s => ?_⟩
  rw [heq, iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_right hf' s le_rfl]
  simp [ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left, hL]

theorem vec_slice0 (x y : ℝ) : ![0, y] + x • (Pi.single 0 1 : Fin 2 → ℝ) = ![x, y] := by
  funext j; fin_cases j <;> simp

theorem vec_slice1 (x y : ℝ) : ![x, 0] + y • (Pi.single 1 1 : Fin 2 → ℝ) = ![x, y] := by
  funext j; fin_cases j <;> simp

/-- **Fubini on `Π`**, in both orders. -/
theorem integral_phaseBox_eq {F : (Fin 2 → ℝ) → ℂ} (hF : Continuous F) :
    ∫ Θ in phaseBox, F Θ = ∫ x in -π..π, ∫ y in -π..π, F ![x, y] ∧
      ∫ Θ in phaseBox, F Θ = ∫ y in -π..π, ∫ x in -π..π, F ![x, y] := by
  set e := MeasurableEquiv.finTwoArrow (α := ℝ)
  set S : Set (ℝ × ℝ) := Icc (-π) π ×ˢ Icc (-π) π with hS
  have hpre : e ⁻¹' S = phaseBox := by
    ext Θ
    simp [hS, e, phaseBox, MeasurableEquiv.finTwoArrow, Pi.le_def, Fin.forall_fin_two]
  have hmp := (volume_preserving_finTwoArrow ℝ).restrict_preimage_emb
    e.measurableEmbedding S
  set G : ℝ × ℝ → ℂ := fun p => F ![p.1, p.2] with hG
  have hGc : Continuous G := hF.comp (by fun_prop)
  have h1 : ∫ Θ in phaseBox, F Θ = ∫ p in S, G p := by
    rw [← hpre, ← hmp.integral_comp' (f := e) G]
    congr 1
    funext Θ
    simp only [hG, e, MeasurableEquiv.finTwoArrow]
    congr 1
    funext j; fin_cases j <;> rfl
  have hint : IntegrableOn G S (volume.prod volume) :=
    hGc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h2 : ∫ p in S, G p = ∫ x in Icc (-π) π, ∫ y in Icc (-π) π, G (x, y) := by
    rw [Measure.volume_eq_prod]
    exact setIntegral_prod G hint
  have h3 : ∫ x in Icc (-π) π, ∫ y in Icc (-π) π, G (x, y) =
      ∫ y in Icc (-π) π, ∫ x in Icc (-π) π, G (x, y) := by
    refine integral_integral_swap ?_
    rw [Measure.prod_restrict]
    exact hint
  have hpi : -π ≤ π := by linarith [Real.pi_pos]
  have hI : ∀ g : ℝ → ℂ, ∫ x in Icc (-π) π, g x = ∫ x in -π..π, g x := fun g => by
    rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hpi]
  constructor
  · rw [h1, h2, hI]
    congr 1; funext x; rw [hI]
  · rw [h1, h2, h3, hI]
    congr 1; funext y; rw [hI]

/-! ## The coefficient bounds -/

theorem torusCoeff_exp_split (k : Zd 2) (x y : ℝ) :
    cexp (-(((∑ i, (k i : ℝ) * (![x, y] : Fin 2 → ℝ) i : ℝ) : ℂ) * I)) =
      cexp (-((k 0 : ℂ) * I) * x) * cexp (-((k 1 : ℂ) * I) * y) := by
  rw [← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- **The three bounds on `c_f(k)`**: the trivial one, and one per nonzero coordinate of `k`, by
three integrations by parts along that coordinate. -/
theorem torusCoeff_bounds {f : (Fin 2 → ℝ) → ℂ} (hf : ContDiff ℝ 3 f) {b : ℝ} (hb0 : 0 ≤ b)
    (hbπ : b < π) (hs : ∀ Θ : Fin 2 → ℝ, (b < |Θ 0| ∨ b < |Θ 1|) → f Θ = 0) {A B : ℝ}
    (hA : ∀ Θ, ‖f Θ‖ ≤ A) (hB : ∀ (i : Fin 2) Θ,
      ‖iteratedFDeriv ℝ 3 f Θ (fun _ => Pi.single i 1)‖ ≤ B) (k : Zd 2) :
    ‖torusCoeff f k‖ ≤ ((2 * π) ^ 2)⁻¹ * (2 * b * (2 * b * A)) ∧
      ∀ i : Fin 2, k i ≠ 0 →
        ‖torusCoeff f k‖ ≤ ((2 * π) ^ 2)⁻¹ * (2 * b * (2 * b * B / |(k i : ℝ)| ^ 3)) := by
  set F : (Fin 2 → ℝ) → ℂ :=
    fun Θ => f Θ * cexp (-(((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * I)) with hFdef
  have hFc : Continuous F := hf.continuous.mul (by fun_prop)
  obtain ⟨hA1, hA2⟩ := integral_phaseBox_eq hFc
  have hFxy : ∀ x y : ℝ, F ![x, y] =
      (f ![x, y] * cexp (-((k 0 : ℂ) * I) * x)) * cexp (-((k 1 : ℂ) * I) * y) := by
    intro x y; simp only [hFdef, torusCoeff_exp_split]; ring
  have hFyx : ∀ x y : ℝ, F ![x, y] =
      (f ![x, y] * cexp (-((k 1 : ℂ) * I) * y)) * cexp (-((k 0 : ℂ) * I) * x) := by
    intro x y; rw [hFxy]; ring
  have hpre : 0 ≤ ((2 * π) ^ 2)⁻¹ := by positivity
  have hcoeff : ‖torusCoeff f k‖ = ((2 * π) ^ 2)⁻¹ * ‖∫ Θ in phaseBox, F Θ‖ := by
    rw [torusCoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpre]
  -- the `y`-outer form: inner integrals along `x`
  have hform0 : ∫ Θ in phaseBox, F Θ = ∫ y in -π..π,
      (∫ x in -π..π, f ![x, y] * cexp (-((k 0 : ℂ) * I) * x)) * cexp (-((k 1 : ℂ) * I) * y) := by
    rw [hA2]
    congr 1; funext y
    simp_rw [hFxy]
    rw [intervalIntegral.integral_mul_const]
  have hform1 : ∫ Θ in phaseBox, F Θ = ∫ x in -π..π,
      (∫ y in -π..π, f ![x, y] * cexp (-((k 1 : ℂ) * I) * y)) * cexp (-((k 0 : ℂ) * I) * x) := by
    rw [hA1]
    congr 1; funext x
    simp_rw [hFyx]
    rw [intervalIntegral.integral_mul_const]
  have hzero0 : ∀ y : ℝ, b < |y| → ∀ x : ℝ, f ![x, y] = 0 := fun y hy x =>
    hs _ (Or.inr (by simpa using hy))
  have hzero1 : ∀ x : ℝ, b < |x| → ∀ y : ℝ, f ![x, y] = 0 := fun x hx y =>
    hs _ (Or.inl (by simpa using hx))
  -- an outer integral whose inner integrals are bounded by `C`
  have houter : ∀ (u : ℝ → ℂ) (c : ℤ) (C : ℝ), (∀ y, ‖u y‖ ≤ C) → (∀ y, b < |y| → u y = 0) →
      ‖∫ y in -π..π, u y * cexp (-((c : ℂ) * I) * y)‖ ≤ 2 * b * C := by
    intro u c C hC hu
    refine norm_integral_pi_le_of_support _ hb0 (fun y => ?_) (fun y hy => ?_)
    · rw [norm_mul, norm_cexp_mul_I_int, mul_one]; exact hC y
    · rw [hu y hy, zero_mul]
  constructor
  · rw [hcoeff]
    gcongr
    rw [hform0]
    refine houter _ (k 1) _ (fun y => ?_) (fun y hy => ?_)
    · exact norm_integral_line_le_trivial (g := fun x => f ![x, y]) hb0
        (fun x hx => hzero1 x hx y) (fun x => hA _) (k 0)
    · simp [hzero0 y hy]
  · intro i hi
    rw [hcoeff]
    gcongr
    fin_cases i
    · rw [hform0]
      refine houter _ (k 1) _ (fun y => ?_) (fun y hy => ?_)
      · obtain ⟨hc, hd⟩ := contDiff_slice hf ![0, y] (Pi.single 0 1)
        have e : (fun x : ℝ => f (![0, y] + x • (Pi.single 0 1 : Fin 2 → ℝ))) =
            fun x => f ![x, y] := by funext x; rw [vec_slice0]
        rw [e] at hc hd
        exact norm_integral_line_le hc hb0 hbπ (fun x hx => hzero1 x hx y)
          (fun x => by rw [hd x]; exact hB 0 _) hi
      · simp [hzero0 y hy]
    · rw [hform1]
      refine houter _ (k 0) _ (fun x => ?_) (fun x hx => ?_)
      · obtain ⟨hc, hd⟩ := contDiff_slice hf ![x, 0] (Pi.single 1 1)
        have e : (fun y : ℝ => f (![x, 0] + y • (Pi.single 1 1 : Fin 2 → ℝ))) =
            fun y => f ![x, y] := by funext y; rw [vec_slice1]
        rw [e] at hc hd
        exact norm_integral_line_le hc hb0 hbπ (fun y hy => hzero0 y hy x)
          (fun y => by rw [hd y]; exact hB 1 _) hi
      · simp [hzero1 x hx]

/-! ## The lemma -/

/-- **`lem:dyadic-coefficient-bound`.** There is an absolute constant `C₀` (here `120`) such that
for `0 < ε ≤ 6`, `A ≥ 0` and `f ∈ C³(ℝ²)` supported in `{|Θ| ≤ 2ε} ∩ {|Θ| < 3}` with
`|∂^α f| ≤ Aε^{-|α|}` for `|α| ≤ 3`, the Fourier coefficients `c_f(k)` on `Π` satisfy
`∑_k |c_f(k)| ≤ C₀A`. -/
theorem dyadic_coefficient_bound :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ ε A : ℝ, 0 < ε → ε ≤ 6 → 0 ≤ A → ∀ f : (Fin 2 → ℝ) → ℂ, ContDiff ℝ 3 f →
      Function.support f ⊆
        {Θ | Real.sqrt (Θ 0 ^ 2 + Θ 1 ^ 2) ≤ 2 * ε ∧ Real.sqrt (Θ 0 ^ 2 + Θ 1 ^ 2) < 3} →
      (∀ k : ℕ, k ≤ 3 → ∀ (v : Fin k → Fin 2) (Θ : Fin 2 → ℝ),
        ‖iteratedFDeriv ℝ k f Θ (fun j => Pi.single (v j) 1)‖ ≤ A * ε⁻¹ ^ k) →
      Summable (fun k : Zd 2 => ‖torusCoeff f k‖) ∧ ∑' k : Zd 2, ‖torusCoeff f k‖ ≤ C₀ * A := by
  refine ⟨120, by norm_num, fun ε A hε hε6 hA0 f hf hsupp hder => ?_⟩
  set b := min (2 * ε) 3 with hb
  have hb0 : 0 ≤ b := le_min (by linarith) (by norm_num)
  have hb2 : b ≤ 2 * ε := min_le_left _ _
  have hbπ : b < π := (min_le_right _ _).trans_lt Real.pi_gt_three
  -- the support
  have hs : ∀ Θ : Fin 2 → ℝ, (b < |Θ 0| ∨ b < |Θ 1|) → f Θ = 0 := by
    intro Θ hΘ
    by_contra hne
    obtain ⟨h1, h2⟩ := hsupp (Function.mem_support.2 hne)
    have hle0 : |Θ 0| ≤ Real.sqrt (Θ 0 ^ 2 + Θ 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    have hle1 : |Θ 1| ≤ Real.sqrt (Θ 0 ^ 2 + Θ 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
    rcases hΘ with h | h
    · rcases min_lt_iff.1 (hb ▸ h.trans_le hle0) with h' | h' <;> linarith
    · rcases min_lt_iff.1 (hb ▸ h.trans_le hle1) with h' | h' <;> linarith
  have hA : ∀ Θ, ‖f Θ‖ ≤ A := by
    intro Θ
    have := hder 0 (by norm_num) Fin.elim0 Θ
    rwa [iteratedFDeriv_zero_apply, pow_zero, mul_one] at this
  have hB : ∀ (i : Fin 2) Θ, ‖iteratedFDeriv ℝ 3 f Θ (fun _ => Pi.single i 1)‖ ≤ A * ε⁻¹ ^ 3 :=
    fun i Θ => hder 3 le_rfl (fun _ => i) Θ
  -- `(2π)⁻² · 4b² ≤ 16ε²/36 ≤ ε²`
  have hpi : ((2 * π) ^ 2)⁻¹ ≤ 1 / 36 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_gt_three]
  have hfac : ((2 * π) ^ 2)⁻¹ * (4 * b ^ 2) ≤ ε ^ 2 := by
    have : 4 * b ^ 2 ≤ 16 * ε ^ 2 := by nlinarith
    calc ((2 * π) ^ 2)⁻¹ * (4 * b ^ 2) ≤ 1 / 36 * (16 * ε ^ 2) := by gcongr
      _ ≤ ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hbound : ∀ k : Zd 2, ∀ i : Fin 2, ‖torusCoeff f k‖ ≤ A * dyadicWeight ε (k i) := by
    intro k i
    obtain ⟨hT, hI⟩ := torusCoeff_bounds hf hb0 hbπ hs hA hB k
    have hT' : ‖torusCoeff f k‖ ≤ A * ε ^ 2 := by
      calc ‖torusCoeff f k‖ ≤ ((2 * π) ^ 2)⁻¹ * (2 * b * (2 * b * A)) := hT
        _ = ((2 * π) ^ 2)⁻¹ * (4 * b ^ 2) * A := by ring
        _ ≤ ε ^ 2 * A := by gcongr
        _ = A * ε ^ 2 := by ring
    unfold dyadicWeight
    split_ifs with hk
    · exact hT'
    · have hk0 : 0 < |(k i : ℝ)| := abs_pos.2 (by exact_mod_cast hk)
      have hI' : ‖torusCoeff f k‖ ≤ A * (ε⁻¹ / |(k i : ℝ)| ^ 3) := by
        calc ‖torusCoeff f k‖ ≤ ((2 * π) ^ 2)⁻¹ * (2 * b * (2 * b * (A * ε⁻¹ ^ 3) /
              |(k i : ℝ)| ^ 3)) := hI i hk
          _ = ((2 * π) ^ 2)⁻¹ * (4 * b ^ 2) * (A * ε⁻¹ ^ 3 / |(k i : ℝ)| ^ 3) := by ring
          _ ≤ ε ^ 2 * (A * ε⁻¹ ^ 3 / |(k i : ℝ)| ^ 3) := by gcongr
          _ = A * (ε⁻¹ / |(k i : ℝ)| ^ 3) := by field_simp
      rw [mul_min_of_nonneg _ _ hA0]
      exact le_min hT' hI'
  have hmaj : ∀ k, ‖torusCoeff f k‖ ≤ A * dyadicMajorant ε k := by
    intro k
    unfold dyadicMajorant
    split_ifs
    · exact hbound k 0
    · exact hbound k 1
  obtain ⟨hGs, hGle⟩ := dyadicMajorant_bound hε hε6
  have hsum : Summable (fun k : Zd 2 => ‖torusCoeff f k‖) :=
    Summable.of_nonneg_of_le (fun k => norm_nonneg _) hmaj (hGs.mul_left A)
  refine ⟨hsum, ?_⟩
  calc ∑' k, ‖torusCoeff f k‖ ≤ ∑' k, A * dyadicMajorant ε k :=
        hsum.tsum_le_tsum hmaj (hGs.mul_left A)
    _ = A * ∑' k, dyadicMajorant ε k := tsum_mul_left
    _ ≤ A * 120 := by gcongr
    _ = 120 * A := by ring

end Pyramids
