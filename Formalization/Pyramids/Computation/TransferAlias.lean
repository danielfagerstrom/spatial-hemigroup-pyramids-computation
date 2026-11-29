/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.SubsamplingSup

/-!
# `lem:alias-sum-levels`: the alias sum from level 2 on

Blueprint: `blueprint/src/parts/07-computation.tex`, `lem:alias-sum-levels`. Review round 1 of the
computation paper, item R5 (2026-11-28). The alias sum of level `n` is
`a_n(Θ) := ∑_{r ≠ 0} (κ_t * A_{n-1})^(θ_r)`, `θ_r := (Θ + 2πr)/q`, the part of the alias formula
(`lem:subsampling-alias`) that the frequencies folded onto `Θ` contribute.

## The route

* **From level 2 on** (`alias_sum_le`), with `C, ρ₀` any constants of the first statement of
  `prop:transfer-uniformly-close`: the transfer of `κ_t * A_{n-1}` is `m Â_{n-1}`; at an alias
  point `m ≤ ρ²/c = 3q²ρ²/8` (`subsTildeD_aliasPt_ge`); `Â_{n-1}` is `2π`-periodic, so it may be
  read at the point `θ̃_r` of `Π` congruent to `θ_r` (`aliasPt_reduce`), which has a coordinate of
  modulus at least `π/q`; there `𝒞_{n-1} ≤ q⁴ρ²/π²` (its factor `i = 0`,
  `continuumTransfer_le_of_normSq_ge`), and `|Â_{n-1} - 𝒞_{n-1}| ≤ Cρ²` by the first statement at
  level `n - 1 ≥ 1`. There are `q² - 1` classes `r ≠ 0`.
* **At level 1** (`alias_sum_one_ge`): `A_0 = δ₀`, so `a_1 = ∑_{r ≠ 0} m(θ_r)`, and `D̃ ≤ 8`
  (`subsTildeD_le_eight`) gives `a_1 ≥ (q² - 1)ρ²/(ρ² + 8)`.
-/

namespace Pyramids

open Complex Finset

/-- **An alias point reduced into `Π`.** For `Θ ∈ Π` and `r ≠ 0` in `{0, …, q-1}²`, some
`k ∈ ℤ²` puts `θ_r + 2πk` in `Π`, at squared distance at least `(π/q)²` from the origin. -/
theorem aliasPt_reduce {q : ℕ} (hq : 0 < q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) {r : Zd 2}
    (hr : r ∈ (aliasReps q).erase 0) :
    ∃ k : Zd 2, (fun j => aliasPt q Θ r j + 2 * Real.pi * k j) ∈ phaseBox ∧
      (Real.pi / q) ^ 2 ≤ (aliasPt q Θ r 0 + 2 * Real.pi * k 0) ^ 2 +
        (aliasPt q Θ r 1 + 2 * Real.pi * k 1) ^ 2 := by
  have hπ := Real.pi_pos
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqR0 : (0 : ℝ) < q := by linarith
  obtain ⟨hr0, hrR⟩ := Finset.mem_erase.1 hr
  -- every coordinate of `θ_r` lies in `[-π/q, 2π - π/q]`
  have hrange : ∀ j, -(Real.pi / q) ≤ aliasPt q Θ r j ∧
      aliasPt q Θ r j ≤ 2 * Real.pi - Real.pi / q := by
    intro j
    obtain ⟨hj0, hjq⟩ := mem_aliasReps.1 hrR j
    have hj0' : (0 : ℝ) ≤ r j := by exact_mod_cast hj0
    have hjq' : (r j : ℝ) ≤ q - 1 := by
      have : r j + 1 ≤ (q : ℤ) := hjq
      have : ((r j : ℤ) : ℝ) + 1 ≤ ((q : ℤ) : ℝ) := by exact_mod_cast this
      simp only [Int.cast_natCast] at this
      linarith
    obtain ⟨hΘ0, hΘ1⟩ := abs_le.1 (abs_le_pi_of_mem_phaseBox hΘ j)
    constructor
    · rw [aliasPt, le_div_iff₀ hqR0, neg_mul, div_mul_cancel₀ _ hqR0.ne']
      nlinarith
    · rw [aliasPt, div_le_iff₀ hqR0, sub_mul, div_mul_cancel₀ _ hqR0.ne']
      nlinarith
  -- the coordinate with `r_j ≥ 1` lies in `[π/q, 2π - π/q]`
  obtain ⟨j₀, hj₀⟩ : ∃ j, r j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hr0 (funext hc)
  have hlo : Real.pi / q ≤ aliasPt q Θ r j₀ := by
    obtain ⟨hj0, -⟩ := mem_aliasReps.1 hrR j₀
    have hj1 : (1 : ℝ) ≤ r j₀ := by exact_mod_cast (show (1 : ℤ) ≤ r j₀ by omega)
    obtain ⟨hΘ0, -⟩ := abs_le.1 (abs_le_pi_of_mem_phaseBox hΘ j₀)
    rw [aliasPt]
    exact div_le_div_of_nonneg_right (by nlinarith) hqR0.le
  have hpq : Real.pi / q ≤ Real.pi := div_le_self hπ.le hqR
  have hpq0 : 0 ≤ Real.pi / q := by positivity
  set k : Zd 2 := fun j => if aliasPt q Θ r j ≤ Real.pi then 0 else -1 with hk
  have hred : ∀ j, aliasPt q Θ r j + 2 * Real.pi * k j =
      if aliasPt q Θ r j ≤ Real.pi then aliasPt q Θ r j else aliasPt q Θ r j - 2 * Real.pi := by
    intro j
    simp only [hk]
    split_ifs <;> push_cast <;> ring
  refine ⟨k, fun j _ => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hrange j
    simp only [Set.mem_Icc]
    rw [hred j]
    split_ifs with hle
    · exact ⟨by linarith [div_le_self hπ.le hqR], hle⟩
    · push Not at hle
      constructor <;> linarith
  · have hsq : (Real.pi / q) ^ 2 ≤ (aliasPt q Θ r j₀ + 2 * Real.pi * k j₀) ^ 2 := by
      have h2 := (hrange j₀).2
      rw [hred j₀]
      split_ifs with hle
      · exact pow_le_pow_left₀ hpq0 hlo 2
      · have h3 : Real.pi / q ≤ -(aliasPt q Θ r j₀ - 2 * Real.pi) := by linarith
        have h4 := pow_le_pow_left₀ hpq0 h3 2
        rwa [neg_sq] at h4
    have hj : j₀ = 0 ∨ j₀ = 1 := by fin_cases j₀ <;> simp
    rcases hj with rfl | rfl
    · nlinarith [sq_nonneg (aliasPt q Θ r 1 + 2 * Real.pi * k 1)]
    · nlinarith [sq_nonneg (aliasPt q Θ r 0 + 2 * Real.pi * k 0)]

/-- **`𝒞_n ≤ q⁴ρ²/π²` away from the origin**: for `n ≥ 1` and `|θ|² ≥ (π/q)²`, the factor `i = 0`
alone gives `𝒞_n(θ) ≤ ρ_q²/|θ|² ≤ q⁴ρ²/π²`. -/
theorem continuumTransfer_le_of_normSq_ge {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 0 < q) {n : ℕ} (hn : 1 ≤ n) {θ : Fin 2 → ℝ}
    (hθ : (Real.pi / q) ^ 2 ≤ θ 0 ^ 2 + θ 1 ^ 2) :
    continuumTransfer h t q n θ ≤ (q : ℝ) ^ 4 * (h / t) ^ 2 / Real.pi ^ 2 := by
  have hπ := Real.pi_pos
  have hqR0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set P := (q * h / t) ^ 2 with hP
  have hP0 : 0 < P := by positivity
  set Y := θ 0 ^ 2 + θ 1 ^ 2 with hY
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hθ
  have hfirst : continuumTransfer h t q (m + 1) θ ≤ (1 + Y / P)⁻¹ := by
    rw [continuumTransfer, Finset.prod_range_succ']
    have hrest : ∏ i ∈ Finset.range m,
        (1 + Y / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * (i + 1))))⁻¹ ≤ 1 :=
      Finset.prod_le_one (fun i _ => (continuumTransfer_factor θ (i + 1)).1.le)
        (fun i _ => (continuumTransfer_factor θ (i + 1)).2)
    have h0 : (1 + Y / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * 0)))⁻¹ = (1 + Y / P)⁻¹ := by
      simp [hP]
    rw [h0]
    have hpos : 0 < (1 + Y / P)⁻¹ := inv_pos.2 (by positivity)
    calc _ ≤ 1 * (1 + Y / P)⁻¹ := mul_le_mul_of_nonneg_right hrest hpos.le
      _ = _ := one_mul _
  have hbound : (1 + Y / P)⁻¹ ≤ P / Y := by
    rw [one_add_div hP0.ne', inv_div]
    exact div_le_div_of_nonneg_left hP0.le hY0 (by linarith)
  have hPY : P / Y ≤ (q : ℝ) ^ 4 * (h / t) ^ 2 / Real.pi ^ 2 := by
    rw [div_le_div_iff₀ hY0 (by positivity), hP]
    have hθ' : Real.pi ^ 2 ≤ (q : ℝ) ^ 2 * Y := by
      rw [div_pow] at hθ
      rwa [div_le_iff₀ (by positivity), mul_comm] at hθ
    have : (q * h / t) ^ 2 = (q : ℝ) ^ 2 * (h / t) ^ 2 := by ring
    rw [this]
    have hr : 0 ≤ (q : ℝ) ^ 2 * (h / t) ^ 2 := by positivity
    nlinarith
  linarith

/-- Every computed level is summable, whatever `ρ`: a renormalized subsample of a summable kernel
is a constant times a summable kernel. -/
theorem summable_computedLevel (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) (n : ℕ) : Summable (computedLevel s h t q n) := by
  induction n with
  | zero => exact summable_deltaZ
  | succ n ih =>
    have hK := summable_kconv (summable_stencilKernel s hh ht) ih
    have hsub := (subsampling_alias hq hK).1
    exact hsub.mul_left _

/-- **`lem:alias-sum-levels`, from level 2 on.** Let `C ≥ 0` and `ρ₀` be constants of the first
statement of `prop:transfer-uniformly-close`. For `ρ = h/t ≤ ρ₀`, `n ≥ 2` and `Θ ∈ Π`, the alias
sum of level `n` is at most `(q² - 1)(3q²/8)(q⁴/π² + C)ρ⁴`. -/
theorem alias_sum_le (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) {C ρ₀ : ℝ} (hC : 0 ≤ C)
    (hfirst : ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ →
      ∀ n : ℕ, 1 ≤ n → ∀ Θ ∈ phaseBox,
        ‖gridFourier (computedLevel s h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ ≤
          C * (h / t) ^ 2 * min 1 ((Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2))
    {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (hρ : h / t ≤ ρ₀) {n : ℕ} (hn : 2 ≤ n)
    {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    ‖∑ r ∈ (aliasReps q).erase 0,
        gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q (n - 1)))
          (aliasPt q Θ r)‖ ≤
      ((q : ℝ) ^ 2 - 1) * (3 * (q : ℝ) ^ 2 / 8) * ((q : ℝ) ^ 4 / Real.pi ^ 2 + C) *
        (h / t) ^ 4 := by
  have hq0 : 0 < q := by omega
  have hπ := Real.pi_pos
  have hρ0 : 0 < h / t := by positivity
  have hA : Summable (computedLevel s h t q (n - 1)) := summable_computedLevel s hh ht hq _
  have hκ := summable_stencilKernel s hh ht
  have hc := aliasC_pos hq0
  -- one term
  have hterm : ∀ r ∈ (aliasReps q).erase 0,
      ‖gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q (n - 1)))
          (aliasPt q Θ r)‖ ≤
        (3 * (q : ℝ) ^ 2 / 8) * ((q : ℝ) ^ 4 / Real.pi ^ 2 + C) * (h / t) ^ 4 := by
    intro r hr
    rw [gridFourier_kconv hκ hA, gridFourier_stencilKernel s hh ht, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (subsTransfer_pos hh ht _)]
    have hm : subsTransfer s h t (aliasPt q Θ r) ≤ (3 * (q : ℝ) ^ 2 / 8) * (h / t) ^ 2 := by
      have := subsTransfer_le_of_le (s := s) hh ht hc (subsTildeD_aliasPt_ge s hh.ne' hq0 hΘ hr)
      calc _ ≤ (h / t) ^ 2 / aliasC q := this
        _ = _ := by unfold aliasC; field_simp
    obtain ⟨k, hkP, hkn⟩ := aliasPt_reduce hq0 hΘ hr
    set θ' : Fin 2 → ℝ := fun j => aliasPt q Θ r j + 2 * Real.pi * k j with hθ'
    have hper := gridFourier_periodic (computedLevel s h t q (n - 1)) (aliasPt q Θ r) k
    rw [← hper]
    have hn1 : 1 ≤ n - 1 := by omega
    have herr := hfirst h t hh ht hρ (n - 1) hn1 θ' hkP
    have hmin : min 1 ((θ' 0 ^ 2 + θ' 1 ^ 2) / (q * h / t) ^ 2) ≤ 1 := min_le_left _ _
    have hCt := continuumTransfer_le_of_normSq_ge hh ht hq0 hn1 (θ := θ') hkn
    have hCt0 := continuumTransfer_pos h t q (n - 1) θ'
    have hF : ‖gridFourier (computedLevel s h t q (n - 1)) θ'‖ ≤
        ((q : ℝ) ^ 4 / Real.pi ^ 2 + C) * (h / t) ^ 2 := by
      have htri := norm_le_insert' (gridFourier (computedLevel s h t q (n - 1)) θ')
        ((continuumTransfer h t q (n - 1) θ' : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hCt0] at htri
      have h2 : C * (h / t) ^ 2 * min 1 ((θ' 0 ^ 2 + θ' 1 ^ 2) / (q * h / t) ^ 2) ≤
          C * (h / t) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ C * (h / t) ^ 2)
        linarith
      have h3 : (q : ℝ) ^ 4 * (h / t) ^ 2 / Real.pi ^ 2 =
          (q : ℝ) ^ 4 / Real.pi ^ 2 * (h / t) ^ 2 := by ring
      nlinarith
    calc subsTransfer s h t (aliasPt q Θ r) * ‖gridFourier (computedLevel s h t q (n - 1)) θ'‖
        ≤ ((3 * (q : ℝ) ^ 2 / 8) * (h / t) ^ 2) *
            (((q : ℝ) ^ 4 / Real.pi ^ 2 + C) * (h / t) ^ 2) :=
          mul_le_mul hm hF (norm_nonneg _) (by positivity)
      _ = _ := by ring
  calc _ ≤ ∑ r ∈ (aliasReps q).erase 0,
        ‖gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q (n - 1)))
          (aliasPt q Θ r)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ (aliasReps q).erase 0,
        (3 * (q : ℝ) ^ 2 / 8) * ((q : ℝ) ^ 4 / Real.pi ^ 2 + C) * (h / t) ^ 4 :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, card_aliasReps_erase hq0]; ring

/-- **`lem:alias-sum-levels`, at level 1.** For every `ρ = h/t > 0` and `Θ ∈ ℝ²` the alias sum of
level `1` is at least `(q² - 1)ρ²/(ρ² + 8)`: there the previous level is the impulse. -/
theorem alias_sum_one_ge (s : PlaneStencil) {q : ℕ} (hq : 0 < q) {h t : ℝ} (hh : 0 < h)
    (ht : 0 < t) (Θ : Fin 2 → ℝ) :
    ((q : ℝ) ^ 2 - 1) * ((h / t) ^ 2 / ((h / t) ^ 2 + 8)) ≤
      ‖∑ r ∈ (aliasReps q).erase 0,
        gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q 0)) (aliasPt q Θ r)‖ := by
  have hκ := summable_stencilKernel s hh ht
  have hsum : ∑ r ∈ (aliasReps q).erase 0,
      gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q 0)) (aliasPt q Θ r) =
        ((∑ r ∈ (aliasReps q).erase 0, subsTransfer s h t (aliasPt q Θ r) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0 : computedLevel s h t q 0 = deltaZ := rfl
    rw [h0, gridFourier_kconv hκ summable_deltaZ, gridFourier_stencilKernel s hh ht,
      gridFourier_deltaZ, mul_one]
  have hpos : 0 ≤ ∑ r ∈ (aliasReps q).erase 0, subsTransfer s h t (aliasPt q Θ r) :=
    Finset.sum_nonneg fun r _ => (subsTransfer_pos hh ht _).le
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
  have hterm : ∀ r ∈ (aliasReps q).erase 0,
      (h / t) ^ 2 / ((h / t) ^ 2 + 8) ≤ subsTransfer s h t (aliasPt q Θ r) := by
    intro r _
    rw [subsTransfer_eq]
    have h8 := subsTildeD_le_eight s hh.ne' (aliasPt q Θ r)
    have h0 := subsTildeD_nonneg s hh.ne' (aliasPt q Θ r)
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  calc ((q : ℝ) ^ 2 - 1) * ((h / t) ^ 2 / ((h / t) ^ 2 + 8))
      = ∑ r ∈ (aliasReps q).erase 0, (h / t) ^ 2 / ((h / t) ^ 2 + 8) := by
        rw [Finset.sum_const, nsmul_eq_mul, card_aliasReps_erase hq]
    _ ≤ _ := Finset.sum_le_sum hterm

/-- **`prop:transfer-uniformly-close` with `lem:alias-sum-levels`**: the constants `C, ρ₀` of the
first statement, and with them the bound `(q² - 1)(3q²/8)(q⁴/π² + C)ρ⁴` on the alias sum of every
level `n ≥ 2`, against the lower bound `(q² - 1)ρ²/(ρ² + 8)` at level `1`. -/
theorem transfer_uniformly_close_alias (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧
      (∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ → ∀ n : ℕ, 1 ≤ n → ∀ Θ ∈ phaseBox,
        ‖gridFourier (computedLevel s h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ ≤
          C * (h / t) ^ 2 * min 1 ((Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)) ∧
      (∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ → ∀ n : ℕ, 2 ≤ n → ∀ Θ ∈ phaseBox,
        ‖∑ r ∈ (aliasReps q).erase 0,
            gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q (n - 1)))
              (aliasPt q Θ r)‖ ≤
          ((q : ℝ) ^ 2 - 1) * (3 * (q : ℝ) ^ 2 / 8) * ((q : ℝ) ^ 4 / Real.pi ^ 2 + C) *
            (h / t) ^ 4) ∧
      ∀ h t : ℝ, 0 < h → 0 < t → ∀ Θ : Fin 2 → ℝ,
        ((q : ℝ) ^ 2 - 1) * ((h / t) ^ 2 / ((h / t) ^ 2 + 8)) ≤
          ‖∑ r ∈ (aliasReps q).erase 0,
            gridFourier (kconv (stencilKernel s h t) (computedLevel s h t q 0))
              (aliasPt q Θ r)‖ := by
  obtain ⟨C, ρ₀, hC, hρ₀, hfirst⟩ := transfer_uniformly_close s hq
  exact ⟨C, ρ₀, hC, hρ₀, hfirst,
    fun h t hh ht hρ n hn Θ hΘ => alias_sum_le s hq hC.le hfirst hh ht hρ hn hΘ,
    fun h t hh ht Θ => alias_sum_one_ge s (by omega) hh ht Θ⟩

end Pyramids
