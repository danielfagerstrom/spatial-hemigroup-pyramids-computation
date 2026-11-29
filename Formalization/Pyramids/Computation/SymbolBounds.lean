/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.SubsamplingAlias
import Pyramids.Helmholtz.CosineBounds

/-!
# `lem:subsampling-symbol-bounds`: two bounds on the symbols

Blueprint: `blueprint/src/parts/07-computation.tex`, `lem:subsampling-symbol-bounds`. Phase 5,
wave 1f.

`D̃_5 = g(θ₁) + g(θ₂)` and `D̃_9 = (2/3)(g(θ₁) + g(θ₂)) + (1/3)(2 - 2cos θ₁ cos θ₂)`
(`subsTildeD_five`, `subsTildeD_nine_split`), so `D̃ ≥ (2/3)(g(θ₁) + g(θ₂))` for both stencils.

* **Jordan's inequality** (Mathlib's `Real.mul_le_sin`) gives `g(x) = 4sin²(|x|/2) ≥ 4x²/π²` for
  `|x| ≤ π` (`gcos_ge_jordan`). That is the lower bound on `Π`; the values of `c_2` are attained at
  `(π, 0)` and `(π, π)`, so `c_2` is the least element of its set (`subsC2_eq`).
* **`𝐘_q < ∞`**: for `Θ ∈ Π` and `r ≠ 0`, a coordinate of `θ_r` lies in `[π/q, 2π - π/q]`, where
  `g ≥ 4/q²` by Jordan's inequality and the periodicity of `g`; so `D̃(θ_r) ≥ 8/(3q²)` for both
  stencils (`subsTildeD_aliasPt_ge`), and each sum is at most `q² · 3q²/8`.
* **The Taylor bound** (2) is `lem:cosine-bounds` at `θ₁, θ₂` and, for the nine-point stencil, at
  `θ₁ ± θ₂` with the weights `2/3, 2/3, 1/6, 1/6` (`subsTildeD_nine_weights`).
-/

namespace Pyramids

theorem gcos_nonneg (x : ℝ) : 0 ≤ gcos x := by
  unfold gcos; linarith [Real.cos_le_one x]

theorem gcos_sub_two_pi (x : ℝ) : gcos (x - 2 * Real.pi) = gcos x := by
  unfold gcos; rw [Real.cos_sub_two_pi]

/-- **Jordan's inequality for `g`**: `g(x) ≥ 4x²/π²` for `|x| ≤ π`. -/
theorem gcos_ge_jordan {x : ℝ} (hx : |x| ≤ Real.pi) : 4 / Real.pi ^ 2 * x ^ 2 ≤ gcos x := by
  have hπ := Real.pi_pos
  set y := |x| / 2 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ Real.pi / 2 := by rw [hy]; linarith
  have hJ := Real.mul_le_sin hy0 hy1
  have hJ0 : 0 ≤ 2 / Real.pi * y := by positivity
  have hsq : (2 / Real.pi * y) ^ 2 ≤ Real.sin y ^ 2 := pow_le_pow_left₀ hJ0 hJ 2
  -- `g(x) = 4 sin²(|x|/2)`
  have hg : gcos x = 4 * Real.sin y ^ 2 := by
    have e1 : Real.cos x = Real.cos (2 * y) := by
      rw [hy, show 2 * (|x| / 2) = |x| by ring, Real.cos_abs]
    rw [gcos, e1, Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq y]
  have hx2 : x ^ 2 = 4 * y ^ 2 := by rw [hy, div_pow, sq_abs]; ring
  rw [hg, hx2]
  have e : (2 / Real.pi * y) ^ 2 = 4 / Real.pi ^ 2 * y ^ 2 := by ring
  nlinarith

/-- `D̃_9 = (2/3)(g(θ₁) + g(θ₂)) + (1/3)(2 - 2cos θ₁ cos θ₂)`. -/
theorem subsTildeD_nine_split {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD .nine h θ = 2 / 3 * (gcos (θ 0) + gcos (θ 1)) +
      1 / 3 * (2 - 2 * (Real.cos (θ 0) * Real.cos (θ 1))) := by
  rw [subsTildeD_nine hh]; unfold gcos; ring

/-- `D̃_9 = (2/3)(g(θ₁) + g(θ₂)) + (1/6)(g(θ₁ + θ₂) + g(θ₁ - θ₂))`. -/
theorem subsTildeD_nine_weights {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD .nine h θ = 2 / 3 * (gcos (θ 0) + gcos (θ 1)) +
      1 / 6 * (gcos (θ 0 + θ 1) + gcos (θ 0 - θ 1)) := by
  rw [subsTildeD_nine hh]; unfold gcos; rw [Real.cos_add, Real.cos_sub]; ring

/-- `D̃ ≥ (2/3)(g(θ₁) + g(θ₂))` for both stencils. -/
theorem subsTildeD_ge_gcos (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    2 / 3 * (gcos (θ 0) + gcos (θ 1)) ≤ subsTildeD s h θ := by
  cases s
  · rw [subsTildeD_five hh]; linarith [gcos_nonneg (θ 0), gcos_nonneg (θ 1)]
  · rw [subsTildeD_nine_split hh]
    have : Real.cos (θ 0) * Real.cos (θ 1) ≤ 1 := by
      have := abs_mul (Real.cos (θ 0)) (Real.cos (θ 1))
      have h1 : |Real.cos (θ 0) * Real.cos (θ 1)| ≤ 1 := by
        rw [this]; exact mul_le_one₀ (Real.abs_cos_le_one _) (abs_nonneg _)
          (Real.abs_cos_le_one _)
      exact (abs_le.1 h1).2
    linarith

theorem abs_le_pi_of_mem_phaseBox {θ : Fin 2 → ℝ} (hθ : θ ∈ phaseBox) (i : Fin 2) :
    |θ i| ≤ Real.pi := abs_le.2 (hθ i (Set.mem_univ i))

theorem normSq_pos_of_ne_zero {θ : Fin 2 → ℝ} (hθ : θ ≠ 0) : 0 < θ 0 ^ 2 + θ 1 ^ 2 := by
  by_contra hc
  apply hθ
  have h0 : θ 0 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1)]
  have h1 : θ 1 = 0 := by nlinarith [sq_nonneg (θ 0), sq_nonneg (θ 1)]
  funext i
  fin_cases i <;> simp [h0, h1]

/-- **The lower bound of `lem:subsampling-symbol-bounds`(1) on `Π`**, with the value of `c_2`. -/
theorem subsTildeD_ge_on_phaseBox (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ phaseBox) :
    (s = .five → 4 / Real.pi ^ 2 * (θ 0 ^ 2 + θ 1 ^ 2) ≤ subsTildeD s h θ) ∧
      (s = .nine → 8 / (3 * Real.pi ^ 2) * (θ 0 ^ 2 + θ 1 ^ 2) ≤ subsTildeD s h θ) := by
  have j0 := gcos_ge_jordan (abs_le_pi_of_mem_phaseBox hθ 0)
  have j1 := gcos_ge_jordan (abs_le_pi_of_mem_phaseBox hθ 1)
  refine ⟨fun hs => ?_, fun hs => ?_⟩
  · subst hs; rw [subsTildeD_five hh]; linarith
  · subst hs
    have := subsTildeD_ge_gcos .nine hh θ
    have e : 8 / (3 * Real.pi ^ 2) * (θ 0 ^ 2 + θ 1 ^ 2) =
        2 / 3 * (4 / Real.pi ^ 2 * θ 0 ^ 2 + 4 / Real.pi ^ 2 * θ 1 ^ 2) := by
      field_simp; ring
    linarith

theorem pi_mem_Icc_neg_pi : Real.pi ∈ Set.Icc (-Real.pi) Real.pi :=
  ⟨by linarith [Real.pi_pos], le_rfl⟩

theorem zero_mem_Icc_neg_pi : (0 : ℝ) ∈ Set.Icc (-Real.pi) Real.pi :=
  ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩

theorem subsC2_eq (s : PlaneStencil) {h c : ℝ} (θ₀ : Fin 2 → ℝ)
    (h₀ : θ₀ ∈ phaseBox) (hne : θ₀ ≠ 0)
    (hval : subsTildeD s h θ₀ / (θ₀ 0 ^ 2 + θ₀ 1 ^ 2) = c)
    (hlow : ∀ θ ∈ phaseBox, c * (θ 0 ^ 2 + θ 1 ^ 2) ≤ subsTildeD s h θ) :
    subsC2 s h = c := by
  refine IsLeast.csInf_eq ⟨⟨θ₀, ⟨h₀, hne⟩, hval⟩, ?_⟩
  rintro _ ⟨θ, ⟨hθ, hθ0⟩, rfl⟩
  exact (le_div_iff₀ (normSq_pos_of_ne_zero hθ0)).2 (hlow θ hθ)

theorem subsC2_five {h : ℝ} (hh : h ≠ 0) : subsC2 .five h = 4 / Real.pi ^ 2 := by
  have hπ := Real.pi_pos
  refine subsC2_eq .five ![Real.pi, 0] ?_ ?_ ?_
    fun θ hθ => (subsTildeD_ge_on_phaseBox .five hh hθ).1 rfl
  · intro i _; fin_cases i
    · exact pi_mem_Icc_neg_pi
    · exact zero_mem_Icc_neg_pi
  · intro e; have := congrFun e 0; simp at this
  · rw [subsTildeD_five hh]
    simp only [gcos, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi, Real.cos_zero]
    field_simp; ring

theorem subsC2_nine {h : ℝ} (hh : h ≠ 0) : subsC2 .nine h = 8 / (3 * Real.pi ^ 2) := by
  have hπ := Real.pi_pos
  refine subsC2_eq .nine ![Real.pi, Real.pi] ?_ ?_ ?_
    fun θ hθ => (subsTildeD_ge_on_phaseBox .nine hh hθ).2 rfl
  · intro i _; fin_cases i <;> exact pi_mem_Icc_neg_pi
  · intro e; have := congrFun e 0; simp at this
  · rw [subsTildeD_nine hh]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi]
    field_simp; ring

/-- **The symbol at an alias point is at least `8/(3q²)`.** For `Θ ∈ Π` and `r ≠ 0` in
`{0, …, q-1}²`, some coordinate of `θ_r = (Θ + 2πr)/q` lies in `[π/q, 2π - π/q]`. -/
theorem subsTildeD_aliasPt_ge (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) {q : ℕ} (hq : 0 < q)
    {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) {r : Zd 2} (hr : r ∈ (aliasReps q).erase 0) :
    8 / (3 * (q : ℝ) ^ 2) ≤ subsTildeD s h (aliasPt q Θ r) := by
  have hπ := Real.pi_pos
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨hr0, hrR⟩ := Finset.mem_erase.1 hr
  obtain ⟨j, hj⟩ : ∃ j, r j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hr0 (funext hc)
  obtain ⟨hj0, hjq⟩ := mem_aliasReps.1 hrR j
  have hj1 : (1 : ℝ) ≤ r j := by exact_mod_cast (show (1 : ℤ) ≤ r j by omega)
  have hjq' : (r j : ℝ) ≤ q - 1 := by
    have : r j + 1 ≤ (q : ℤ) := hjq
    have : ((r j : ℤ) : ℝ) + 1 ≤ ((q : ℤ) : ℝ) := by exact_mod_cast this
    simp only [Int.cast_natCast] at this
    linarith
  obtain ⟨hΘ0, hΘ1⟩ := abs_le.1 (abs_le_pi_of_mem_phaseBox hΘ j)
  set x := aliasPt q Θ r j with hx
  have hxlo : Real.pi / q ≤ x := by
    rw [hx, aliasPt]; exact div_le_div_of_nonneg_right (by nlinarith) hqR.le
  have hxhi : x ≤ 2 * Real.pi - Real.pi / q := by
    rw [hx, aliasPt, div_le_iff₀ hqR, sub_mul, div_mul_cancel₀ _ hqR.ne']
    nlinarith
  -- `g(x) ≥ 4/q²`
  have hsq : 4 / (q : ℝ) ^ 2 = 4 / Real.pi ^ 2 * (Real.pi / q) ^ 2 := by field_simp
  have hpq : 0 ≤ Real.pi / q := by positivity
  have hg : 4 / (q : ℝ) ^ 2 ≤ gcos x := by
    rcases le_total x Real.pi with hxp | hxp
    · have := gcos_ge_jordan (x := x) (by rw [abs_of_nonneg (by linarith)]; exact hxp)
      have h2 := pow_le_pow_left₀ hpq hxlo 2
      rw [hsq]
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans this
    · rw [← gcos_sub_two_pi]
      have hab : |x - 2 * Real.pi| = 2 * Real.pi - x := by
        rw [abs_of_nonpos (by linarith)]; ring
      have := gcos_ge_jordan (x := x - 2 * Real.pi) (by rw [hab]; linarith)
      have h2 := pow_le_pow_left₀ hpq (show Real.pi / q ≤ 2 * Real.pi - x by linarith) 2
      have e : (x - 2 * Real.pi) ^ 2 = (2 * Real.pi - x) ^ 2 := by ring
      rw [hsq]
      rw [e] at this
      exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans this
  have hge := subsTildeD_ge_gcos s hh (aliasPt q Θ r)
  have key : ∀ i : Fin 2, gcos (aliasPt q Θ r i) ≤
      gcos (aliasPt q Θ r 0) + gcos (aliasPt q Θ r 1) := by
    rw [Fin.forall_fin_two]
    exact ⟨by linarith [gcos_nonneg (aliasPt q Θ r 1)],
      by linarith [gcos_nonneg (aliasPt q Θ r 0)]⟩
  have hj' := key j
  rw [← hx] at hj'
  have e : 8 / (3 * (q : ℝ) ^ 2) = 2 / 3 * (4 / (q : ℝ) ^ 2) := by field_simp; ring
  rw [e]
  linarith

/-- **`lem:subsampling-symbol-bounds`(1).** `c_2 = 4/π²` for the five-point and `8/(3π²)` for the
nine-point stencil, `D̃(θ) ≥ c_2|θ|²` on `Π`, and `𝐘_q < ∞`. -/
theorem subsampling_symbol_bounds_1 (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ}
    (hq : 2 ≤ q) :
    (s = .five → subsC2 s h = 4 / Real.pi ^ 2) ∧
      (s = .nine → subsC2 s h = 8 / (3 * Real.pi ^ 2)) ∧
      (∀ θ ∈ phaseBox, subsC2 s h * (θ 0 ^ 2 + θ 1 ^ 2) ≤ subsTildeD s h θ) ∧
      subsYq s h q < ⊤ := by
  refine ⟨fun hs => by subst hs; exact subsC2_five hh.ne',
    fun hs => by subst hs; exact subsC2_nine hh.ne', fun θ hθ => ?_, ?_⟩
  · cases s
    · rw [subsC2_five hh.ne']; exact (subsTildeD_ge_on_phaseBox .five hh.ne' hθ).1 rfl
    · rw [subsC2_nine hh.ne']; exact (subsTildeD_ge_on_phaseBox .nine hh.ne' hθ).2 rfl
  · have hq0 : 0 < q := by omega
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
    have hδ : 0 < 8 / (3 * (q : ℝ) ^ 2) := by positivity
    refine lt_of_le_of_lt (iSup₂_le fun Θ hΘ => Finset.sum_le_card_nsmul _ _
      (ENNReal.ofReal (1 / (8 / (3 * (q : ℝ) ^ 2)))) fun r hr => ?_) ?_
    · exact ENNReal.ofReal_le_ofReal
        (one_div_le_one_div_of_le hδ (subsTildeD_aliasPt_ge s hh.ne' hq0 hΘ hr))
    · rw [nsmul_eq_mul]
      exact ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top

/-- **`lem:subsampling-symbol-bounds`(2).** `T(θ) := |θ|² - D̃(θ)` satisfies
`0 ≤ T(θ) ≤ |θ|⁴/12` for every `θ ∈ ℝ²`. -/
theorem subsampling_symbol_bounds_2 (s : PlaneStencil) {h : ℝ} (hh : 0 < h) (θ : Fin 2 → ℝ) :
    0 ≤ θ 0 ^ 2 + θ 1 ^ 2 - subsTildeD s h θ ∧
      θ 0 ^ 2 + θ 1 ^ 2 - subsTildeD s h θ ≤ (θ 0 ^ 2 + θ 1 ^ 2) ^ 2 / 12 := by
  set a := θ 0
  set b := θ 1
  obtain ⟨⟨ha0, ha1⟩, -⟩ := cosine_bounds a
  obtain ⟨⟨hb0, hb1⟩, -⟩ := cosine_bounds b
  cases s
  · rw [subsTildeD_five hh.ne']
    have : a ^ 4 + b ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    constructor <;> linarith
  · rw [subsTildeD_nine_weights hh.ne']
    obtain ⟨⟨hp0, hp1⟩, -⟩ := cosine_bounds (a + b)
    obtain ⟨⟨hm0, hm1⟩, -⟩ := cosine_bounds (a - b)
    have e2 : a ^ 2 + b ^ 2 = 2 / 3 * (a ^ 2 + b ^ 2) + 1 / 6 * ((a + b) ^ 2 + (a - b) ^ 2) := by
      ring
    have e4 : (a ^ 2 + b ^ 2) ^ 2 =
        2 / 3 * (a ^ 4 + b ^ 4) + 1 / 6 * ((a + b) ^ 4 + (a - b) ^ 4) := by ring
    constructor <;> nlinarith
end Pyramids
