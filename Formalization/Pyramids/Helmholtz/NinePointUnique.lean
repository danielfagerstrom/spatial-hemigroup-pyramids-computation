/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.NinePointRotation
import Pyramids.Helmholtz.MehrstellenSplitting

/-!
# `prop:nine-point-family-unique`: the nine-point stencil is the one isotropic at order `h²`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:nine-point-family-unique`. Phase 5,
wave 1g.

* **The expansion.** `h²D_β = (1-β)(g(x) + g(y)) + (β/2)(g(x+y) + g(x-y))`, and the bound
  `0 ≤ g(z) - z² + z⁴/12 ≤ z⁶/360` of `lem:cosine-bounds` at the four arguments gives
  `|D_β - |ω|² + (h²/12)(ω₁⁴ + ω₂⁴ + 6βω₁²ω₂²)| ≤ C_βh⁴|ω|⁶`, `C_β = (|1-β| + 4|β|)/360`.
* **Isotropy** at order `h²` is read at `(1, 1)` and `(√2, 0)`; `D_{1/3} = D_9` by the formulas.
* **The gap** between the axis and the diagonal is the expansion at `β ≠ 1/3` and
  `prop:nine-point-family-rotation` at `β = 1/3`.
* **The family.** The symbol of a nine-point stencil is written in coordinates
  (`nineStencilSymbol_coord`). Two signed permutations, `flipX` and `swapXY`, reduce an invariant
  stencil to three weights `c_0`, `c_a`, `c_d`; consistency at `ω = 0` and at `ω = e₁`, read as
  limits, gives `c_0 + 4c_a + 4c_d = 0` and `c_a + 2c_d = 1`, and the symbol is `D_β`, `β = 2c_d`.
  Conversely the weights are determined by the symbol at `h = 1` (`nineStencil_weights_unique`:
  `Ae^{-ix} + B + Ce^{ix} = 0` for all `x` forces `A = B = C = 0`, read at `x = 0, π, π/2`, once in
  each variable). So a stencil with symbol `D_β` has the weights `2β - 4`, `1 - β`, `β/2`, a
  function of `|m₁| + |m₂|`; an additive bijection of `ℤ²` permuting `{±e₁, ±e₂}` permutes the
  absolute values of the coordinates (`signedPerm_abs`), which gives invariance. Consistency is the
  expansion.
-/

namespace Pyramids

open Filter Asymptotics
open scoped Topology

/-- `h²D_β = (1-β)(g(x) + g(y)) + (β/2)(g(x+y) + g(x-y))`. -/
theorem betaSymbol_mul_sq {h : ℝ} (hh : 0 < h) (β : ℝ) (ω : Fin 2 → ℝ) :
    h ^ 2 * betaSymbol β h ω = (1 - β) * (gcos (h * ω 0) + gcos (h * ω 1)) +
      β / 2 * (gcos (h * ω 0 + h * ω 1) + gcos (h * ω 0 - h * ω 1)) := by
  have hh2 : h ^ 2 ≠ 0 := by positivity
  simp only [betaSymbol, fivePointSymbol, gridSymbol, crossSymbol, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul, gcos, Real.cos_add, Real.cos_sub]
  field_simp
  ring

/-- `(x+y)⁶ + (x-y)⁶ ≤ 8(x² + y²)³`. -/
theorem add_pow_six_add_sub_pow_six_le (x y : ℝ) :
    (x + y) ^ 6 + (x - y) ^ 6 ≤ 8 * (x ^ 2 + y ^ 2) ^ 3 := by
  have : 8 * (x ^ 2 + y ^ 2) ^ 3 - ((x + y) ^ 6 + (x - y) ^ 6) =
      6 * (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2 := by ring
  have h0 : 0 ≤ 6 * (x ^ 2 + y ^ 2) * (x ^ 2 - y ^ 2) ^ 2 := by positivity
  linarith

/-- **The remainder of `D_β` at order `h⁴`**: with `C_β = (|1-β| + 4|β|)/360`,
`|D_β(ω) - |ω|² + (h²/12)(ω₁⁴ + ω₂⁴ + 6βω₁²ω₂²)| ≤ C_βh⁴|ω|⁶`. -/
theorem betaSymbol_remainder {h : ℝ} (hh : 0 < h) (β : ℝ) (ω : Fin 2 → ℝ) :
    |betaSymbol β h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
        h ^ 2 / 12 * (ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2)| ≤
      (|1 - β| + 4 * |β|) / 360 * h ^ 4 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 := by
  set x := h * ω 0
  set y := h * ω 1
  have hh2 : 0 < h ^ 2 := by positivity
  -- `h²E` as the weighted sum of the remainders `R(z) = g(z) - z² + z⁴/12`
  have e : h ^ 2 * (betaSymbol β h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
      h ^ 2 / 12 * (ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2)) =
      (1 - β) * ((gcos x - x ^ 2 + x ^ 4 / 12) + (gcos y - y ^ 2 + y ^ 4 / 12)) +
        β / 2 * ((gcos (x + y) - (x + y) ^ 2 + (x + y) ^ 4 / 12) +
          (gcos (x - y) - (x - y) ^ 2 + (x - y) ^ 4 / 12)) := by
    rw [mul_add, mul_sub, betaSymbol_mul_sq hh]
    simp only [x, y]
    ring
  have R : ∀ z : ℝ, |gcos z - z ^ 2 + z ^ 4 / 12| ≤ z ^ 6 / 360 := fun z => by
    obtain ⟨-, ⟨a, b⟩, -⟩ := cosine_bounds z
    rw [abs_le]; constructor <;> nlinarith [pow_two_nonneg (z ^ 3)]
  have hb : |h ^ 2 * (betaSymbol β h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
      h ^ 2 / 12 * (ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2))| ≤
      (|1 - β| + 4 * |β|) / 360 * (x ^ 2 + y ^ 2) ^ 3 := by
    rw [e]
    have t1 : |(1 - β) * ((gcos x - x ^ 2 + x ^ 4 / 12) + (gcos y - y ^ 2 + y ^ 4 / 12))| ≤
        |1 - β| * ((x ^ 2 + y ^ 2) ^ 3 / 360) := by
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (abs_add_le _ _).trans ?_
      have := R x; have := R y
      have : x ^ 6 + y ^ 6 ≤ (x ^ 2 + y ^ 2) ^ 3 := by
        have e6 : (x ^ 2 + y ^ 2) ^ 3 - (x ^ 6 + y ^ 6) =
            3 * x ^ 4 * y ^ 2 + 3 * x ^ 2 * y ^ 4 := by
          ring
        have : 0 ≤ 3 * x ^ 4 * y ^ 2 + 3 * x ^ 2 * y ^ 4 := by positivity
        linarith
      linarith
    have t2 : |β / 2 * ((gcos (x + y) - (x + y) ^ 2 + (x + y) ^ 4 / 12) +
        (gcos (x - y) - (x - y) ^ 2 + (x - y) ^ 4 / 12))| ≤
        |β| * (4 * (x ^ 2 + y ^ 2) ^ 3 / 360) := by
      rw [abs_mul, abs_div, abs_two]
      have h2 : |(gcos (x + y) - (x + y) ^ 2 + (x + y) ^ 4 / 12) +
          (gcos (x - y) - (x - y) ^ 2 + (x - y) ^ 4 / 12)| ≤ 8 * (x ^ 2 + y ^ 2) ^ 3 / 360 := by
        refine (abs_add_le _ _).trans ?_
        have := R (x + y); have := R (x - y)
        have := add_pow_six_add_sub_pow_six_le x y
        linarith
      calc |β| / 2 * _ ≤ |β| / 2 * (8 * (x ^ 2 + y ^ 2) ^ 3 / 360) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
    refine (abs_add_le _ _).trans ?_
    have : (|1 - β| + 4 * |β|) / 360 * (x ^ 2 + y ^ 2) ^ 3 =
        |1 - β| * ((x ^ 2 + y ^ 2) ^ 3 / 360) + |β| * (4 * (x ^ 2 + y ^ 2) ^ 3 / 360) := by ring
    linarith
  rw [abs_mul, abs_of_pos hh2] at hb
  have ex : (x ^ 2 + y ^ 2) ^ 3 = h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 := by
    simp only [x, y]; ring
  rw [ex] at hb
  have : h ^ 2 * |betaSymbol β h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
      h ^ 2 / 12 * (ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2)| ≤
      h ^ 2 * ((|1 - β| + 4 * |β|) / 360 * h ^ 4 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3) := by
    calc _ ≤ _ := hb
      _ = _ := by ring
  exact le_of_mul_le_mul_left this hh2

/-- **`prop:nine-point-family-unique`, the expansion.** For each `β`, at fixed `ω`,
`D_β(ω) = |ω|² - (h²/12)(ω₁⁴ + ω₂⁴ + 6βω₁²ω₂²) + O(h⁴)` as `h → 0`. -/
theorem nine_point_family_unique_expansion (β : ℝ) (ω : Fin 2 → ℝ) :
    (fun h : ℝ => betaSymbol β h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
        h ^ 2 / 12 * (ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2)) =O[𝓝[>] 0]
      fun h : ℝ => h ^ 4 := by
  refine IsBigO.of_bound ((|1 - β| + 4 * |β|) / 360 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 4)]
  calc _ ≤ _ := betaSymbol_remainder hh β ω
    _ = _ := by ring

/-- **`prop:nine-point-family-unique`, isotropy at order `h²`.** The `h²` term is a function of
`|ω|` exactly at `β = 1/3`, where `D_β = D_9`. -/
theorem nine_point_family_unique_isotropic (β : ℝ) :
    ((∃ f : ℝ → ℝ, ∀ ω : Fin 2 → ℝ,
        ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2 = f (ω 0 ^ 2 + ω 1 ^ 2)) ↔ β = 1 / 3) ∧
      ∀ h : ℝ, 0 < h → ∀ ω : Fin 2 → ℝ, betaSymbol (1 / 3) h ω = ninePointSymbol h ω := by
  refine ⟨⟨fun ⟨f, hf⟩ => ?_, fun hβ => ⟨fun r => r ^ 2, fun ω => by rw [hβ]; ring⟩⟩,
    fun h hh ω => ?_⟩
  · have h1 := hf ![1, 1]
    have h2 := hf ![Real.sqrt 2, 0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2]; norm_num
    rw [hs2, h4] at h2
    norm_num at h1 h2
    linarith
  · have hh2 : h ^ 2 ≠ 0 := by positivity
    simp only [betaSymbol, fivePointSymbol, gridSymbol, crossSymbol, ninePointSymbol,
      Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
    ring

/-- **`prop:nine-point-family-unique`, the axis and the diagonal.** For `ω = e₁`,
`ω' = (e₁ + e₂)/√2` there is `c > 0` with `|D_β(ω) - D_β(ω')| ≥ ch⁴` for all small `h > 0`, and
`≥ ch²` as well when `β ≠ 1/3`; so `h⁻⁶|D_β(ω) - D_β(ω')| → ∞` as `h → 0`. -/
theorem nine_point_family_unique_gap (β : ℝ) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      c * h ^ 4 ≤ |betaSymbol β h ![1, 0] -
        betaSymbol β h ![1 / Real.sqrt 2, 1 / Real.sqrt 2]| ∧
      (β ≠ 1 / 3 → c * h ^ 2 ≤ |betaSymbol β h ![1, 0] -
        betaSymbol β h ![1 / Real.sqrt 2, 1 / Real.sqrt 2]|)) ∧
      Tendsto (fun h : ℝ => (h ^ 6)⁻¹ * |betaSymbol β h ![1, 0] -
        betaSymbol β h ![1 / Real.sqrt 2, 1 / Real.sqrt 2]|) (𝓝[>] 0) atTop := by
  set Δ : ℝ → ℝ := fun h => betaSymbol β h ![1, 0] -
    betaSymbol β h ![1 / Real.sqrt 2, 1 / Real.sqrt 2] with hΔ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, hs2, one_pow]
  have hq4 : (1 / Real.sqrt 2) ^ 4 = 1 / 4 := by
    rw [show (1 / Real.sqrt 2) ^ 4 = ((1 / Real.sqrt 2) ^ 2) ^ 2 by ring, hq]; norm_num
  have hlow : ∃ c : ℝ, 0 < c ∧ ∀ᶠ h in 𝓝[>] (0 : ℝ),
      c * h ^ 4 ≤ |Δ h| ∧ (β ≠ 1 / 3 → c * h ^ 2 ≤ |Δ h|) := by
    by_cases hβ : β = 1 / 3
    · -- `D_{1/3} = D_9`, and `prop:nine-point-family-rotation`
      refine ⟨1 / 1440, by norm_num, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      obtain ⟨hh0, hh1⟩ := hh
      refine ⟨?_, fun h' => absurd hβ h'⟩
      subst hβ
      have iso := (nine_point_family_unique_isotropic (1 / 3)).2 h hh0
      have rot := (nine_point_family_rotation hh0).2.2.2.2.2 1 zero_le_one
      simp only [one_pow, mul_one] at rot
      simp only [hΔ, iso]
      have h6 : h ^ 6 ≤ h ^ 4 := pow_le_pow_of_le_one hh0.le hh1.le (by norm_num)
      have h40 : 0 ≤ h ^ 4 := by positivity
      rw [abs_sub_comm]
      refine le_trans ?_ (le_abs_self _)
      linarith
    · -- the expansion at both points
      set a := |1 - 3 * β| with ha
      have ha0 : 0 < a := abs_pos.2 (by intro h; apply hβ; linarith)
      set C := (|1 - β| + 4 * |β|) / 360 with hC
      have hC0 : 0 < C := by
        have : 0 < |1 - β| + 4 * |β| := by
          rcases eq_or_ne β 0 with h | h
          · rw [h]; norm_num
          · have := abs_pos.2 h; positivity
        positivity
      refine ⟨a / 48, by positivity, ?_⟩
      have hδ : 0 < min 1 (a / (96 * C)) := lt_min one_pos (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hδ] with h hh
      obtain ⟨hh0, hh1⟩ := hh
      have hh1' : h ≤ 1 := (lt_of_lt_of_le hh1 (min_le_left _ _)).le
      have hh2' : h ≤ a / (96 * C) := (lt_of_lt_of_le hh1 (min_le_right _ _)).le
      have r1 := betaSymbol_remainder hh0 β ![1, 0]
      have r2 := betaSymbol_remainder hh0 β ![1 / Real.sqrt 2, 1 / Real.sqrt 2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at r1 r2
      rw [hq, hq4] at r2
      norm_num at r1 r2
      rw [abs_le, ← hC] at r1 r2
      -- `|Δ| ≥ (a/24)h² - 2Ch⁴ ≥ (a/48)h²`
      have hmain : a / 48 * h ^ 2 ≤ |Δ h| := by
        have hh2 : h ^ 2 ≤ h := by nlinarith
        have h4 : C * h ^ 4 ≤ a / 96 * h ^ 2 := by
          have : C * h ^ 2 ≤ a / 96 := by
            have := mul_le_mul_of_nonneg_left (hh2.trans hh2') hC0.le
            have e : C * (a / (96 * C)) = a / 96 := by field_simp
            nlinarith
          have : C * h ^ 4 = (C * h ^ 2) * h ^ 2 := by ring
          nlinarith [sq_nonneg h]
        simp only [hΔ]
        norm_num
        rcases abs_choice (1 - 3 * β) with hab | hab
        · rw [← ha] at hab
          rw [abs_sub_comm]
          refine le_trans ?_ (le_abs_self _)
          nlinarith
        · rw [← ha] at hab
          refine le_trans ?_ (le_abs_self _)
          nlinarith
      refine ⟨le_trans ?_ hmain, fun _ => hmain⟩
      have : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1' (by norm_num)
      exact mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨c, hc, hev⟩ := hlow
  refine ⟨⟨c, hc, hev⟩, ?_⟩
  -- `h⁻⁶|Δ| ≥ c(h⁻¹)²`
  have hlim : Tendsto (fun h : ℝ => c * (h⁻¹) ^ 2) (𝓝[>] 0) atTop :=
    ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      tendsto_inv_nhdsGT_zero).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ hlim
  filter_upwards [hev, self_mem_nhdsWithin] with h hh hh0
  have hh0' : (0 : ℝ) < h := hh0
  have e : c * h⁻¹ ^ 2 = (h ^ 6)⁻¹ * (c * h ^ 4) := by field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left hh.1 (by positivity)

/-! ## The weights of a nine-point stencil -/

theorem mem_nineBox_iff (m : Zd 2) : m ∈ nineBox ↔ |m 0| ≤ 1 ∧ |m 1| ≤ 1 := by
  simp only [nineBox, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    Fin.forall_fin_two, abs_le]
  omega

theorem nineBox_eq : nineBox = {![-1, -1], ![-1, 0], ![-1, 1], ![0, -1], ![0, 0], ![0, 1],
    ![1, -1], ![1, 0], ![1, 1]} := by
  ext m
  simp only [nineBox, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, zd2_eq_iff,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.forall_fin_two]
  omega

/-- `e^{ix}`. -/
noncomputable def stencilExp (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem stencilExp_add (x y : ℝ) : stencilExp (x + y) = stencilExp x * stencilExp y := by
  simp only [stencilExp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem stencilExp_zero : stencilExp 0 = 1 := by simp [stencilExp]

theorem stencilExp_neg_add (x : ℝ) : stencilExp (-x) + stencilExp x = 2 * (Real.cos x : ℂ) := by
  rw [Complex.ofReal_cos, Complex.cos, stencilExp, stencilExp]
  push_cast
  ring_nf

/-- **The symbol of a nine-point stencil in coordinates**, `x = hω₁`, `y = hω₂`. -/
theorem nineStencilSymbol_coord (h : ℝ) (c : Zd 2 → ℝ) (ω : Fin 2 → ℝ) :
    nineStencilSymbol h c ω = -((((h ^ 2)⁻¹ : ℝ) : ℂ) *
      (stencilExp (-(h * ω 0)) * ((c ![-1, -1] : ℂ) * stencilExp (-(h * ω 1)) + c ![-1, 0] +
          c ![-1, 1] * stencilExp (h * ω 1)) +
        ((c ![0, -1] : ℂ) * stencilExp (-(h * ω 1)) + c ![0, 0] +
          c ![0, 1] * stencilExp (h * ω 1)) +
        stencilExp (h * ω 0) * ((c ![1, -1] : ℂ) * stencilExp (-(h * ω 1)) + c ![1, 0] +
          c ![1, 1] * stencilExp (h * ω 1)))) := by
  have term : ∀ m : Zd 2, Complex.exp (((h * ∑ i, (m i : ℝ) * ω i : ℝ) : ℂ) * Complex.I) =
      stencilExp ((m 0 : ℝ) * (h * ω 0)) * stencilExp ((m 1 : ℝ) * (h * ω 1)) := by
    intro m
    rw [← stencilExp_add, stencilExp, Fin.sum_univ_two]
    congr 2
    ring_nf
  unfold nineStencilSymbol
  simp_rw [term]
  rw [nineBox_eq]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_singleton]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_neg,
    Int.cast_one, Int.cast_zero, neg_one_mul, one_mul, zero_mul, stencilExp_zero, mul_one]
  ring

/-- **A stencil with one weight at the centre, one on the axes and one on the diagonals** has the
symbol `-h⁻²(c_0 + 2c_a(cos x + cos y) + 4c_d cos x cos y)`. -/
theorem nineStencilSymbol_sym {c : Zd 2 → ℝ} {c0 ca cd : ℝ}
    (hpat : c ![0, 0] = c0 ∧ c ![1, 0] = ca ∧ c ![-1, 0] = ca ∧ c ![0, 1] = ca ∧
      c ![0, -1] = ca ∧ c ![1, 1] = cd ∧ c ![1, -1] = cd ∧ c ![-1, 1] = cd ∧ c ![-1, -1] = cd)
    (h : ℝ) (ω : Fin 2 → ℝ) :
    nineStencilSymbol h c ω = ((-(h ^ 2)⁻¹ * (c0 + 2 * ca * (Real.cos (h * ω 0) +
      Real.cos (h * ω 1)) + 4 * cd * (Real.cos (h * ω 0) * Real.cos (h * ω 1))) : ℝ) : ℂ) := by
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, p8⟩ := hpat
  rw [nineStencilSymbol_coord, p0, p1, p2, p3, p4, p5, p6, p7, p8]
  have ex := stencilExp_neg_add (h * ω 0)
  have ey := stencilExp_neg_add (h * ω 1)
  have e : stencilExp (-(h * ω 0)) * ((cd : ℂ) * stencilExp (-(h * ω 1)) + ca +
          cd * stencilExp (h * ω 1)) +
        ((ca : ℂ) * stencilExp (-(h * ω 1)) + c0 + ca * stencilExp (h * ω 1)) +
        stencilExp (h * ω 0) * ((cd : ℂ) * stencilExp (-(h * ω 1)) + ca +
          cd * stencilExp (h * ω 1)) =
      c0 + ca * ((stencilExp (-(h * ω 0)) + stencilExp (h * ω 0)) +
        (stencilExp (-(h * ω 1)) + stencilExp (h * ω 1))) +
        cd * ((stencilExp (-(h * ω 0)) + stencilExp (h * ω 0)) *
          (stencilExp (-(h * ω 1)) + stencilExp (h * ω 1))) := by ring
  rw [e, ex, ey]
  push_cast
  ring

/-- With `c_0 + 4c_a + 4c_d = 0` and `c_a + 2c_d = 1`, the formula is `D_β`, `β = 2c_d`. -/
theorem sym_formula_eq_beta {c0 ca cd : ℝ} (h0 : c0 + 4 * ca + 4 * cd = 0)
    (h1 : ca + 2 * cd = 1) (h : ℝ) (ω : Fin 2 → ℝ) :
    -(h ^ 2)⁻¹ * (c0 + 2 * ca * (Real.cos (h * ω 0) + Real.cos (h * ω 1)) +
      4 * cd * (Real.cos (h * ω 0) * Real.cos (h * ω 1))) = betaSymbol (2 * cd) h ω := by
  have hc0 : c0 = -4 * ca - 4 * cd := by linarith
  have hca : ca = 1 - 2 * cd := by linarith
  rw [hc0, hca]
  simp only [betaSymbol, fivePointSymbol, gridSymbol, crossSymbol, Fin.sum_univ_two,
    Pi.smul_apply, smul_eq_mul]
  ring

/-! ## Signed permutations as additive bijections -/

theorem mem_axisNbrs_two (n : Zd 2) :
    n ∈ axisNbrs 2 ↔ ((n 0 = 1 ∨ n 0 = -1) ∧ n 1 = 0) ∨ (n 0 = 0 ∧ (n 1 = 1 ∨ n 1 = -1)) := by
  simp only [axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_two, zd2_eq_iff, Pi.neg_apply, zbasis00,
    zbasis01, zbasis10, zbasis11]
  omega

/-- An additive bijection of `ℤ²` that permutes `{±e₁, ±e₂}` permutes the absolute values of the
coordinates. -/
theorem signedPerm_abs (s : Zd 2 ≃+ Zd 2) (hs : s '' axisNbrs 2 = axisNbrs 2) (m : Zd 2) :
    (|s m 0| = |m 0| ∧ |s m 1| = |m 1|) ∨ (|s m 0| = |m 1| ∧ |s m 1| = |m 0|) := by
  have hmem : ∀ i : Fin 2, s (zbasis i) ∈ axisNbrs 2 := fun i => by
    rw [← hs]; exact Set.mem_image_of_mem s ⟨i, Or.inl rfl⟩
  have hm : m = m 0 • zbasis 0 + m 1 • zbasis 1 := by
    rw [zd2_eq_iff]; simp
  have hsm : s m = m 0 • s (zbasis 0) + m 1 • s (zbasis 1) := by
    conv_lhs => rw [hm]
    rw [map_add, map_zsmul, map_zsmul]
  have h01 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i => by fin_cases i <;> simp
  have hne1 : s (zbasis 1) ≠ s (zbasis 0) := fun e => by
    have := s.injective e
    simp [zd2_eq_iff] at this
  have hne2 : s (zbasis 1) ≠ -s (zbasis 0) := fun e => by
    rw [← map_neg] at e
    have := s.injective e
    simp [zd2_eq_iff] at this
  obtain ⟨i, hu | hu⟩ := hmem 0 <;> obtain ⟨j, hv | hv⟩ := hmem 1 <;>
    rcases h01 i with rfl | rfl <;> rcases h01 j with rfl | rfl <;>
    first
    | (exfalso; rw [hu, hv] at hne1; exact hne1 rfl)
    | (exfalso; rw [hu, hv] at hne2; simp at hne2; done)
    | (left; rw [hsm, hu, hv]; simp; done)
    | (right; rw [hsm, hu, hv]; simp)

/-- The signed permutation `(n₁, n₂) ↦ (-n₁, n₂)`. -/
def flipX : Zd 2 ≃+ Zd 2 where
  toFun n := ![-n 0, n 1]
  invFun n := ![-n 0, n 1]
  left_inv n := by rw [zd2_eq_iff]; simp
  right_inv n := by rw [zd2_eq_iff]; simp
  map_add' a b := by rw [zd2_eq_iff]; simp; ring

/-- The signed permutation `(n₁, n₂) ↦ (n₂, n₁)`. -/
def swapXY : Zd 2 ≃+ Zd 2 where
  toFun n := ![n 1, n 0]
  invFun n := ![n 1, n 0]
  left_inv n := by rw [zd2_eq_iff]; simp
  right_inv n := by rw [zd2_eq_iff]; simp
  map_add' a b := by rw [zd2_eq_iff]; simp

theorem axisNbrs_image_of_involutive (s : Zd 2 ≃+ Zd 2) (hinv : ∀ n, s (s n) = n)
    (hpres : ∀ n ∈ axisNbrs 2, s n ∈ axisNbrs 2) : s '' axisNbrs 2 = axisNbrs 2 := by
  ext n
  constructor
  · rintro ⟨m, hm, rfl⟩; exact hpres m hm
  · intro hn; exact ⟨s n, hpres n hn, hinv n⟩

theorem flipX_image : flipX '' axisNbrs 2 = axisNbrs 2 :=
  axisNbrs_image_of_involutive _ (fun n => by simp [flipX, zd2_eq_iff]) fun n hn => by
    rw [mem_axisNbrs_two] at hn ⊢
    simp only [flipX, AddEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero, Matrix.cons_val_one]
    omega

theorem swapXY_image : swapXY '' axisNbrs 2 = axisNbrs 2 :=
  axisNbrs_image_of_involutive _ (fun n => by simp [swapXY, zd2_eq_iff]) fun n hn => by
    rw [mem_axisNbrs_two] at hn ⊢
    simp only [swapXY, AddEquiv.coe_mk, Equiv.coe_fn_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    omega

/-! ## Uniqueness of the weights -/

/-- `Ae^{-ix} + B + Ce^{ix} = 0` for every real `x` forces `A = B = C = 0`. -/
theorem trig_three_eq_zero {A B C : ℂ}
    (h : ∀ x : ℝ, A * stencilExp (-x) + B + C * stencilExp x = 0) : A = 0 ∧ B = 0 ∧ C = 0 := by
  have e : ∀ x : ℝ, stencilExp x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := fun x => by
    rw [stencilExp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h0 := h 0
  have h1 := h Real.pi
  have h2 := h (Real.pi / 2)
  rw [e, e] at h0 h1 h2
  simp only [neg_zero, Real.cos_zero, Real.sin_zero, Real.cos_neg, Real.sin_neg, Real.cos_pi,
    Real.sin_pi, Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_one,
    Complex.ofReal_zero, Complex.ofReal_neg, neg_zero, zero_mul, add_zero, zero_add,
    mul_one] at h0 h1 h2
  have hB : B = 0 := by linear_combination (h0 + h1) / 2
  have hAC : A + C = 0 := by linear_combination (h0 - h1) / 2
  have hI : Complex.I * (C - A) = 0 := by linear_combination h2 - hB
  have hCA : C - A = 0 := (mul_eq_zero.1 hI).resolve_left Complex.I_ne_zero
  refine ⟨?_, hB, ?_⟩
  · linear_combination (hAC - hCA) / 2
  · linear_combination (hAC + hCA) / 2

/-- **The weights of a nine-point stencil are determined by its symbol** at `h = 1`. -/
theorem nineStencil_weights_unique {c c' : Zd 2 → ℝ}
    (h : ∀ ω : Fin 2 → ℝ, nineStencilSymbol 1 c ω = nineStencilSymbol 1 c' ω) :
    ∀ m ∈ nineBox, c m = c' m := by
  set d : Zd 2 → ℂ := fun m => (c m : ℂ) - c' m with hd
  have hrow : ∀ x y : ℝ,
      stencilExp (-x) * (d ![-1, -1] * stencilExp (-y) + d ![-1, 0] + d ![-1, 1] * stencilExp y) +
        (d ![0, -1] * stencilExp (-y) + d ![0, 0] + d ![0, 1] * stencilExp y) +
        stencilExp x * (d ![1, -1] * stencilExp (-y) + d ![1, 0] + d ![1, 1] * stencilExp y) =
          0 := by
    intro x y
    have := h ![x, y]
    rw [nineStencilSymbol_coord, nineStencilSymbol_coord] at this
    simp only [one_pow, inv_one, Complex.ofReal_one, one_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_inj] at this
    simp only [hd]
    linear_combination this
  -- the rows vanish
  have hrows : ∀ a : ℤ, a = -1 ∨ a = 0 ∨ a = 1 → ∀ y : ℝ,
      d ![a, -1] * stencilExp (-y) + d ![a, 0] + d ![a, 1] * stencilExp y = 0 := by
    intro a ha y
    have := trig_three_eq_zero
      (A := d ![-1, -1] * stencilExp (-y) + d ![-1, 0] + d ![-1, 1] * stencilExp y)
      (B := d ![0, -1] * stencilExp (-y) + d ![0, 0] + d ![0, 1] * stencilExp y)
      (C := d ![1, -1] * stencilExp (-y) + d ![1, 0] + d ![1, 1] * stencilExp y)
      (fun x => by linear_combination hrow x y)
    rcases ha with rfl | rfl | rfl
    · exact this.1
    · exact this.2.1
    · exact this.2.2
  intro m hm
  rw [mem_nineBox_iff, abs_le, abs_le] at hm
  have hm0 : m 0 = -1 ∨ m 0 = 0 ∨ m 0 = 1 := by omega
  have hm1 : m 1 = -1 ∨ m 1 = 0 ∨ m 1 = 1 := by omega
  have hmeq : m = ![m 0, m 1] := by rw [zd2_eq_iff]; simp
  have key := trig_three_eq_zero (A := d ![m 0, -1]) (B := d ![m 0, 0]) (C := d ![m 0, 1])
    (fun y => by linear_combination hrows (m 0) hm0 y)
  have hdm : d m = 0 := by
    rw [hmeq]
    rcases hm1 with h1 | h1 | h1 <;> rw [h1]
    · exact key.1
    · exact key.2.1
    · exact key.2.2
  have : (c m : ℂ) = c' m := by
    have := hdm; simp only [hd] at this; exact sub_eq_zero.1 this
  exact_mod_cast this

/-- `g(h)/h² → 1` as `h → 0⁺`. -/
theorem tendsto_gcos_div_sq : Tendsto (fun h : ℝ => gcos h / h ^ 2) (𝓝[>] 0) (𝓝 1) := by
  have hlo : Tendsto (fun h : ℝ => 1 - h ^ 2 / 12) (𝓝[>] 0) (𝓝 1) := by
    have : Tendsto (fun h : ℝ => 1 - h ^ 2 / 12) (𝓝 0) (𝓝 (1 - 0 ^ 2 / 12)) :=
      (continuous_const.sub ((continuous_pow 2).div_const 12)).tendsto 0
    simpa using this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh2 : 0 < h ^ 2 := by have : (0 : ℝ) < h := hh; positivity
    obtain ⟨⟨-, b⟩, -⟩ := cosine_bounds h
    rw [le_div_iff₀ hh2]
    nlinarith
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh2 : 0 < h ^ 2 := by have : (0 : ℝ) < h := hh; positivity
    obtain ⟨⟨a, -⟩, -⟩ := cosine_bounds h
    rw [div_le_iff₀ hh2]
    linarith

theorem tendsto_sq_nhdsGT_zero : Tendsto (fun h : ℝ => h ^ 2) (𝓝[>] 0) (𝓝 0) := by
  have : Tendsto (fun h : ℝ => h ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
  simpa using this.mono_left nhdsWithin_le_nhds

/-- **`prop:nine-point-family-unique`, the family.** The nine-point stencils invariant under the
signed permutations and consistent with `Δ` are exactly those with `D_L = D_β` for some real `β`
(at every mesh `h > 0` and every `ω`). -/
theorem nine_point_family_unique_char (c : Zd 2 → ℝ) :
    (IsSignedPermInvariantStencil c ∧ IsConsistentStencil c) ↔
      ∃ β : ℝ, ∀ h : ℝ, 0 < h → ∀ ω : Fin 2 → ℝ,
        nineStencilSymbol h c ω = ((betaSymbol β h ω : ℝ) : ℂ) := by
  constructor
  · rintro ⟨hinv, hcons⟩
    -- invariance: one weight at the centre, one on the axes, one on the diagonals
    have box : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → ![a, b] ∈ nineBox := fun a b ha hb => by
      rw [mem_nineBox_iff]; simpa using ⟨ha, hb⟩
    have fx : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → c ![-a, b] = c ![a, b] := fun a b ha hb => by
      have := hinv flipX flipX_image ![a, b] (box a b ha hb)
      simpa [flipX] using this
    have sw : ∀ a b : ℤ, |a| ≤ 1 → |b| ≤ 1 → c ![b, a] = c ![a, b] := fun a b ha hb => by
      have := hinv swapXY swapXY_image ![a, b] (box a b ha hb)
      simpa [swapXY] using this
    have e1 := fx 1 0 (by norm_num) (by norm_num)
    have e2 := sw 1 0 (by norm_num) (by norm_num)
    have e3 := sw (-1) 0 (by norm_num) (by norm_num)
    have e4 := fx 1 1 (by norm_num) (by norm_num)
    have e5 := sw (-1) 1 (by norm_num) (by norm_num)
    have e6 := fx 1 (-1) (by norm_num) (by norm_num)
    have hpat : c ![0, 0] = c ![0, 0] ∧ c ![1, 0] = c ![1, 0] ∧ c ![-1, 0] = c ![1, 0] ∧
        c ![0, 1] = c ![1, 0] ∧ c ![0, -1] = c ![1, 0] ∧ c ![1, 1] = c ![1, 1] ∧
        c ![1, -1] = c ![1, 1] ∧ c ![-1, 1] = c ![1, 1] ∧ c ![-1, -1] = c ![1, 1] := by
      refine ⟨rfl, rfl, e1, e2, ?_, rfl, ?_, e4, ?_⟩
      · rw [e3, e1]
      · rw [e5, e4]
      · rw [e6, e5, e4]
    set c0 := c ![0, 0]
    set ca := c ![1, 0]
    set cd := c ![1, 1]
    have hsym := nineStencilSymbol_sym hpat
    -- consistency, read on real functions
    have hlim : ∀ ω : Fin 2 → ℝ, Tendsto (fun h : ℝ => -(h ^ 2)⁻¹ * (c0 + 2 * ca *
        (Real.cos (h * ω 0) + Real.cos (h * ω 1)) + 4 * cd * (Real.cos (h * ω 0) *
          Real.cos (h * ω 1))) - (ω 0 ^ 2 + ω 1 ^ 2)) (𝓝[>] 0) (𝓝 0) := by
      intro ω
      have h1 := hcons ω
      simp_rw [hsym] at h1
      rw [← isBigO_norm_left] at h1
      simp_rw [← Complex.ofReal_sub, Complex.norm_real] at h1
      exact (isBigO_norm_left.1 h1).trans_tendsto tendsto_sq_nhdsGT_zero
    -- the mass: `c_0 + 4c_a + 4c_d = 0`
    have hK : c0 + 4 * ca + 4 * cd = 0 := by
      have hl := hlim ![0, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        Real.cos_zero, mul_one] at hl
      have ht := tendsto_sq_nhdsGT_zero.mul hl
      rw [zero_mul] at ht
      have heq : (fun h : ℝ => h ^ 2 * (-(h ^ 2)⁻¹ * (c0 + 2 * ca * (1 + 1) + 4 * cd) -
          (0 ^ 2 + 0 ^ 2))) =ᶠ[𝓝[>] 0] fun _ => -(c0 + 4 * ca + 4 * cd) := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have : h ≠ 0 := ne_of_gt hh
        field_simp
        ring
      have := tendsto_nhds_unique (ht.congr' heq) tendsto_const_nhds
      linarith
    -- consistency at `e₁`: `c_a + 2c_d = 1`
    have hL : ca + 2 * cd = 1 := by
      have hl := hlim ![1, 0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero,
        Real.cos_zero, mul_one] at hl
      have hg : Tendsto (fun h : ℝ => (ca + 2 * cd) * (gcos h / h ^ 2) - 1) (𝓝[>] 0)
          (𝓝 ((ca + 2 * cd) * 1 - 1)) :=
        (tendsto_gcos_div_sq.const_mul _).sub_const 1
      have heq : (fun h : ℝ => -(h ^ 2)⁻¹ * (c0 + 2 * ca * (Real.cos h + 1) +
          4 * cd * Real.cos h) - (1 ^ 2 + 0 ^ 2)) =ᶠ[𝓝[>] 0]
          fun h => (ca + 2 * cd) * (gcos h / h ^ 2) - 1 := by
        filter_upwards [self_mem_nhdsWithin] with h hh
        have : h ≠ 0 := ne_of_gt hh
        have hc0 : c0 = -4 * ca - 4 * cd := by linarith
        rw [hc0, gcos]
        field_simp
        ring
      have := tendsto_nhds_unique (hl.congr' heq) hg
      linarith
    refine ⟨2 * cd, fun h _ ω => ?_⟩
    rw [hsym, sym_formula_eq_beta hK hL]
  · rintro ⟨β, hβ⟩
    refine ⟨?_, ?_⟩
    · -- invariance: the weights are those of `D_β`, which depend on `|m₁| + |m₂|` alone
      set cβ : Zd 2 → ℝ := fun m =>
        if |m 0| + |m 1| = 0 then 2 * β - 4 else if |m 0| + |m 1| = 1 then 1 - β else β / 2
        with hcβ
      have hpatβ : cβ ![0, 0] = 2 * β - 4 ∧ cβ ![1, 0] = 1 - β ∧ cβ ![-1, 0] = 1 - β ∧
          cβ ![0, 1] = 1 - β ∧ cβ ![0, -1] = 1 - β ∧ cβ ![1, 1] = β / 2 ∧
          cβ ![1, -1] = β / 2 ∧ cβ ![-1, 1] = β / 2 ∧ cβ ![-1, -1] = β / 2 := by
        simp only [hcβ, Matrix.cons_val_zero, Matrix.cons_val_one]
        norm_num
      have hsymβ := nineStencilSymbol_sym hpatβ
      have hagree : ∀ ω : Fin 2 → ℝ, nineStencilSymbol 1 c ω = nineStencilSymbol 1 cβ ω := by
        intro ω
        rw [hβ 1 one_pos, hsymβ, sym_formula_eq_beta (by ring) (by ring),
          show 2 * (β / 2) = β by ring]
      have hw := nineStencil_weights_unique hagree
      intro s hs m hm
      have habs := signedPerm_abs s hs m
      have hsm : s m ∈ nineBox := by
        rw [mem_nineBox_iff] at hm ⊢
        rcases habs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
        · exact hm
        · exact ⟨hm.2, hm.1⟩
      rw [hw (s m) hsm, hw m hm]
      simp only [hcβ]
      rcases habs with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
      rw [add_comm]
    · -- consistency, from the remainder bound
      intro ω
      set r := ω 0 ^ 2 + ω 1 ^ 2 with hr
      set Q := ω 0 ^ 4 + ω 1 ^ 4 + 6 * β * ω 0 ^ 2 * ω 1 ^ 2 with hQ
      refine IsBigO.of_bound (|Q| / 12 + (|1 - β| + 4 * |β|) / 360 * r ^ 3) ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with h hh
      obtain ⟨hh0, hh1⟩ := hh
      rw [hβ h hh0 ω, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg h)]
      have hrem := betaSymbol_remainder hh0 β ω
      have h4 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh0.le hh1.le (by norm_num)
      have hr3 : 0 ≤ (|1 - β| + 4 * |β|) / 360 * r ^ 3 := by positivity
      have e : betaSymbol β h ω - r = (betaSymbol β h ω - r + h ^ 2 / 12 * Q) - h ^ 2 / 12 * Q := by
        ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2 / 12)]
      have : (|1 - β| + 4 * |β|) / 360 * h ^ 4 * r ^ 3 ≤
          (|1 - β| + 4 * |β|) / 360 * r ^ 3 * h ^ 2 := by
        have := mul_le_mul_of_nonneg_left h4 hr3
        linarith
      nlinarith [abs_nonneg Q]

end Pyramids
