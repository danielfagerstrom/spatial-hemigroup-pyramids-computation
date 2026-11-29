/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.LinePowers
import Mathlib.Analysis.Polynomial.Basic

/-!
# `prop:helmholtz-subsampling`(2): the line at index `γ ≥ 2`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:helmholtz-subsampling`, Step 3 and
clause (2). Wave 2, group L, Q-0281.

**Step 3, one geometric ratio** (`one_ratio`): if `p(m)xᵐ + E(m) = p'(m)yᵐ` for every `m ∈ ℕ`,
with polynomials `p`, `p'` bounded below by some `δ > 0` on `ℕ` and `E(m)/xᵐ → 0`, then `x = y`,
`p = p'` and `E = 0`. Clause (3) uses it with `E` the transverse residues of the axis marginal,
clause (2) with `E = 0`.

**Clause (2).** The subsample of `κ_t^{*γ}` on `hℤ` has coefficients `(1-a)^{2γ} P(qm) a^{qm}` and a
coarse member `C(1-a')^{2γ'} P'(m) a'^m` (`lineHelmKernel_eq`); Step 3 gives `a' = aᵠ` and
`P(q ·) ∝ P'`, so `γ' = γ` by the degrees, and the ratio of the two leading coefficients, which is
`(γ(γ-1)/2)(1+x)/(1-x)` at `x = a²` (`linePoly_coeff_ratio`), would satisfy
`(1+x)/(1-x) = q(1+xᵠ)/(1-xᵠ)`. But `(1+x)(1-xᵠ) < q(1-x)(1+xᵠ)` for `0 < x < 1`, `q ≥ 2`
(`coth_ratio_lt`), by induction on `q` with Bernoulli's inequality: the blueprint's "`x coth x` is
strictly increasing", in algebraic form.
-/

namespace Pyramids

open AffineHemigroup

open Filter Finset
open scoped Topology

/-! ## Step 3: one geometric ratio -/

/-- A polynomial times `rᵐ`, `0 ≤ r < 1`, tends to `0` along `ℕ`. Mathlib types only. -/
theorem poly_mul_geom_tendsto (p : Polynomial ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun m : ℕ => p.eval (m : ℝ) * r ^ m) atTop (𝓝 0) := by
  have h : ∀ i ∈ range (p.natDegree + 1),
      Tendsto (fun m : ℕ => p.coeff i * ((m : ℝ) ^ i * r ^ m)) atTop (𝓝 0) := by
    intro i _
    simpa using (tendsto_pow_const_mul_const_pow_of_abs_lt_one i
      (by rw [abs_of_nonneg hr0]; exact hr1)).const_mul (p.coeff i)
  have h2 := tendsto_finsetSum _ h
  simp only [Finset.sum_const_zero] at h2
  refine h2.congr fun m => ?_
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A polynomial that tends to `0` along `ℕ` is `0`. Mathlib types only. -/
theorem poly_eq_zero_of_tendsto (p : Polynomial ℝ)
    (h : Tendsto (fun m : ℕ => p.eval (m : ℝ)) atTop (𝓝 0)) : p = 0 := by
  by_cases hd : 0 < p.degree
  · have h1 : Tendsto (fun m : ℕ => |p.eval (m : ℝ)|) atTop atTop :=
      (Polynomial.abs_tendsto_atTop p hd).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => |p.eval (m : ℝ)|) atTop (𝓝 0) := by
      simpa using h.abs
    exact (not_tendsto_nhds_of_tendsto_atTop h1 0 h2).elim
  · push Not at hd
    rw [Polynomial.eq_C_of_degree_le_zero hd] at h ⊢
    simp only [Polynomial.eval_C] at h
    rw [tendsto_const_nhds_iff.1 h, map_zero]

/-- **Step 3, one geometric ratio**: if `p(m)xᵐ + E(m) = p'(m)yᵐ` on `ℕ`, with `p, p' ≥ δ > 0` on
`ℕ` and `E(m)/xᵐ → 0`, then `x = y`, `p = p'` and `E = 0`. Mathlib types only. -/
theorem one_ratio {x y δ : ℝ} (hx : 0 < x) (hy : 0 < y) (p p' : Polynomial ℝ)
    (hp : ∀ m : ℕ, δ ≤ p.eval (m : ℝ)) (hp' : ∀ m : ℕ, δ ≤ p'.eval (m : ℝ)) (hδ : 0 < δ)
    (E : ℕ → ℝ) (hE : Tendsto (fun m => E m / x ^ m) atTop (𝓝 0))
    (h : ∀ m : ℕ, p.eval (m : ℝ) * x ^ m + E m = p'.eval (m : ℝ) * y ^ m) :
    x = y ∧ p = p' ∧ ∀ m, E m = 0 := by
  have hxy : x = y := by
    rcases lt_trichotomy y x with hlt | heq | hgt
    · have h1 : Tendsto (fun m : ℕ => p'.eval (m : ℝ) * (y / x) ^ m - E m / x ^ m) atTop
          (𝓝 0) := by
        simpa using (poly_mul_geom_tendsto p' (div_nonneg hy.le hx.le)
          ((div_lt_one hx).2 hlt)).sub hE
      have h2 : ∀ m : ℕ, p'.eval (m : ℝ) * (y / x) ^ m - E m / x ^ m = p.eval (m : ℝ) := by
        intro m
        have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
        rw [div_pow, eq_comm, ← sub_eq_zero]
        field_simp
        linear_combination (h m)
      have := ge_of_tendsto' h1 fun m => (h2 m).symm ▸ hp m
      linarith
    · exact heq.symm
    · have hr0 : 0 ≤ x / y := div_nonneg hx.le hy.le
      have hr : x / y < 1 := (div_lt_one hy).2 hgt
      have h1 : Tendsto (fun m : ℕ => p.eval (m : ℝ) * (x / y) ^ m + E m / x ^ m * (x / y) ^ m)
          atTop (𝓝 0) := by
        simpa using (poly_mul_geom_tendsto p hr0 hr).add
          (hE.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr))
      have h2 : ∀ m : ℕ, p.eval (m : ℝ) * (x / y) ^ m + E m / x ^ m * (x / y) ^ m =
          p'.eval (m : ℝ) := by
        intro m
        have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
        have hym : y ^ m ≠ 0 := (pow_pos hy m).ne'
        rw [div_pow, eq_comm, ← sub_eq_zero]
        field_simp
        linear_combination (-1 : ℝ) * (h m)
      have := ge_of_tendsto' h1 fun m => (h2 m).symm ▸ hp' m
      linarith
  subst hxy
  have hpp : p' - p = 0 := by
    refine poly_eq_zero_of_tendsto _ (hE.congr fun m => ?_)
    rw [Polynomial.eval_sub]
    have hxm : x ^ m ≠ 0 := (pow_pos hx m).ne'
    rw [div_eq_iff hxm]
    linear_combination (h m)
  have hpp' : p = p' := (sub_eq_zero.1 hpp).symm
  refine ⟨rfl, hpp', fun m => ?_⟩
  have := h m
  rw [hpp'] at this
  linarith

/-! ## The inequality behind "`x coth x` is strictly increasing" -/

/-- `xᵠ(1 + q(1-x)) ≤ 1` for `0 < x < 1`, by Bernoulli's inequality. Mathlib types only. -/
theorem pow_mul_bernoulli_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (q : ℕ) :
    x ^ q * (1 + q * (1 - x)) ≤ 1 := by
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ x⁻¹ - 1 by
    have : 0 < x⁻¹ := inv_pos.2 hx0
    linarith) q
  have h1 : 1 - x ≤ x⁻¹ - 1 := by
    rw [← one_div, le_sub_iff_add_le, le_div_iff₀ hx0]
    nlinarith [sq_nonneg (1 - x)]
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hxq : 0 ≤ x ^ q := pow_nonneg hx0.le q
  calc x ^ q * (1 + q * (1 - x)) ≤ x ^ q * (1 + q * (x⁻¹ - 1)) := by gcongr
    _ ≤ x ^ q * (1 + (x⁻¹ - 1)) ^ q := by gcongr
    _ = 1 := by rw [add_sub_cancel, ← mul_pow, mul_inv_cancel₀ hx0.ne', one_pow]

/-- `(1+x)(1-xᵠ) < q(1-x)(1+xᵠ)` for `0 < x < 1` and `q ≥ 2`. Mathlib types only. -/
theorem coth_ratio_lt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {q : ℕ} (hq : 2 ≤ q) :
    (1 + x) * (1 - x ^ q) < q * (1 - x) * (1 + x ^ q) := by
  induction q, hq using Nat.le_induction with
  | base =>
    push_cast
    nlinarith [mul_pos (sub_pos.2 hx1) (mul_pos (sub_pos.2 hx1) (sub_pos.2 hx1))]
  | succ q hq ih =>
    have hb := pow_mul_bernoulli_le hx0 hx1 q
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (sub_pos.2 hx1).le (sub_nonneg.2 hb)]

/-! ## The ratio of the two leading coefficients -/

theorem linePoly_coeff_top_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    0 < (linePoly j x).coeff j := by
  rw [linePoly_coeff_top, lineWeight_top hx0 hx1]
  have : 0 < 1 - x := by linarith
  positivity

/-- The coefficient of `N^l` in `P_{l+1}(x)` is `((l+1)(l+2)/2)(1+x)/(1-x)` times that of
`N^{l+1}`: the blueprint's `(γ(γ-1)/2) coth s`, with `γ = l + 2` and `x = e^{-2s}`. -/
theorem linePoly_coeff_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (l : ℕ) :
    (linePoly (l + 1) x).coeff l =
      ((l : ℝ) + 1) * (l + 2) / 2 * ((1 + x) / (1 - x)) * (linePoly (l + 1) x).coeff (l + 1) := by
  rw [linePoly_coeff_next, linePoly_coeff_top, lineWeight_top hx0 hx1, lineWeight_next hx0 hx1,
    Nat.factorial_succ]
  have h1 : 1 - x ≠ 0 := by linarith
  have hf : (l.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-! ## Clause (2) -/

theorem root_of_range {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ a + a⁻¹ = 2 + h ^ 2 / t ^ 2 :=
  geomKernel_root (by
    have : 0 < h ^ 2 / t ^ 2 := by positivity
    linarith)

theorem helmKernel_one_smul (h t : ℝ) (γ q : ℕ) (M : ℕ) :
    helmKernel 1 h t γ ((q : ℤ) • fun _ => (M : ℤ)) = lineHelmKernel h t γ ((q * M : ℕ) : ℤ) := by
  rw [lineHelmKernel]
  congr 1

/-- **`prop:helmholtz-subsampling`(2)**, the line at index `γ ≥ 2`: the subsample is not exact, for
any `t > 0`. -/
theorem subsampling_line_not_exact {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ} (hγ : 2 ≤ γ)
    {t : ℝ} (ht : 0 < t) : ¬ IsExactSubsample 1 h q t γ := by
  rintro ⟨C, hC, t', ht', γ', hγ', hex⟩
  obtain ⟨l, rfl⟩ : ∃ l, γ = l + 2 := ⟨γ - 2, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', γ' = j' + 1 := ⟨γ' - 1, by omega⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqh : 0 < (q : ℝ) * h := by positivity
  obtain ⟨a, ha0, ha1, hab⟩ := root_of_range hh ht
  obtain ⟨a', ha0', ha1', hab'⟩ := root_of_range hqh ht'
  have hx0 : 0 < a ^ 2 := by positivity
  have hx1 : a ^ 2 < 1 := by nlinarith
  have hx0' : 0 < a' ^ 2 := by positivity
  have hx1' : a' ^ 2 < 1 := by nlinarith
  set K := (1 - a) ^ (2 * (l + 1 + 1)) with hK
  set K' := C * (1 - a') ^ (2 * (j' + 1)) with hK'
  have hK0 : 0 < K := pow_pos (by linarith) _
  have hK0' : 0 < K' := mul_pos hC (pow_pos (by linarith) _)
  set p : Polynomial ℝ := Polynomial.C K *
    (linePoly (l + 1) (a ^ 2)).comp (Polynomial.C (q : ℝ) * Polynomial.X) with hp
  set p' : Polynomial ℝ := Polynomial.C K' * linePoly j' (a' ^ 2) with hp'
  have hpe : ∀ M : ℕ, p.eval (M : ℝ) = K * (linePoly (l + 1) (a ^ 2)).eval ((q * M : ℕ) : ℝ) := by
    intro M
    simp [hp, Polynomial.eval_comp]
  have hpe' : ∀ M : ℕ, p'.eval (M : ℝ) = K' * (linePoly j' (a' ^ 2)).eval (M : ℝ) := by
    intro M
    simp [hp']
  have key : ∀ M : ℕ, p.eval (M : ℝ) * (a ^ q) ^ M + 0 = p'.eval (M : ℝ) * a' ^ M := by
    intro M
    have h1 := hex fun _ => (M : ℤ)
    rw [helmKernel_one_smul] at h1
    have e2 : helmKernel 1 (q * h) t' (j' + 1) (fun _ => (M : ℤ)) =
        lineHelmKernel (q * h) t' (j' + 1) (M : ℤ) := rfl
    rw [e2, lineHelmKernel_eq hh ht ha0 ha1 hab, lineHelmKernel_eq hqh ht' ha0' ha1' hab'] at h1
    rw [hpe, hpe', add_zero, ← pow_mul]
    linear_combination h1
  have hδ : 0 < min K K' := lt_min hK0 hK0'
  have hlow : ∀ M : ℕ, min K K' ≤ p.eval (M : ℝ) := fun M => by
    rw [hpe]
    have := one_le_linePoly_eval hx0 hx1 (l + 1) (q * M)
    exact (min_le_left _ _).trans (by nlinarith)
  have hlow' : ∀ M : ℕ, min K K' ≤ p'.eval (M : ℝ) := fun M => by
    rw [hpe']
    have := one_le_linePoly_eval hx0' hx1' j' M
    exact (min_le_right _ _).trans (by nlinarith)
  obtain ⟨hratio, hpp, -⟩ := one_ratio (pow_pos ha0 q) ha0' p p' hlow hlow' hδ (fun _ => 0)
    (by simp) key
  -- the degrees: `γ' = γ`
  have hdeg : p.natDegree = l + 1 := by
    rw [hp, Polynomial.natDegree_C_mul hK0.ne', Polynomial.natDegree_comp,
      Polynomial.natDegree_C_mul_X _ hq0.ne', linePoly_natDegree hx0 hx1, mul_one]
  have hdeg' : p'.natDegree = j' := by
    rw [hp', Polynomial.natDegree_C_mul hK0'.ne', linePoly_natDegree hx0' hx1']
  have hj : j' = l + 1 := by rw [← hdeg', ← hpp, hdeg]
  subst hj
  -- the two leading coefficients
  have hco : ∀ n : ℕ, K * ((linePoly (l + 1) (a ^ 2)).coeff n * (q : ℝ) ^ n) =
      K' * (linePoly (l + 1) (a' ^ 2)).coeff n := by
    intro n
    have := congrArg (fun P : Polynomial ℝ => P.coeff n) hpp
    simp only [hp, hp', Polynomial.coeff_C_mul, Polynomial.comp_C_mul_X_coeff] at this
    exact this
  have htop := hco (l + 1)
  have hnext := hco l
  rw [linePoly_coeff_ratio hx0 hx1, linePoly_coeff_ratio hx0' hx1'] at hnext
  set T := (linePoly (l + 1) (a ^ 2)).coeff (l + 1)
  set T' := (linePoly (l + 1) (a' ^ 2)).coeff (l + 1)
  have hT : 0 < T := linePoly_coeff_top_pos hx0 hx1 _
  set s := ((l : ℝ) + 1) * (l + 2) / 2
  have hs : 0 < s := by positivity
  have hx' : a' ^ 2 = (a ^ 2) ^ q := by rw [← hratio, ← pow_mul, ← pow_mul, mul_comm]
  -- `(1+x)/(1-x) = q(1+x')/(1-x')`
  have hR : (1 + a ^ 2) / (1 - a ^ 2) = q * ((1 + a' ^ 2) / (1 - a' ^ 2)) := by
    have hpos : 0 < K * T * (q : ℝ) ^ l * s := by positivity
    have e : (1 + a ^ 2) / (1 - a ^ 2) * (K * T * (q : ℝ) ^ l * s) =
        q * ((1 + a' ^ 2) / (1 - a' ^ 2)) * (K * T * (q : ℝ) ^ l * s) := by
      have e1 : K' * T' = K * (T * (q : ℝ) ^ (l + 1)) := htop.symm
      calc (1 + a ^ 2) / (1 - a ^ 2) * (K * T * (q : ℝ) ^ l * s)
          = K * (s * ((1 + a ^ 2) / (1 - a ^ 2)) * T * (q : ℝ) ^ l) := by ring
        _ = K' * (s * ((1 + a' ^ 2) / (1 - a' ^ 2)) * T') := hnext
        _ = s * ((1 + a' ^ 2) / (1 - a' ^ 2)) * (K' * T') := by ring
        _ = q * ((1 + a' ^ 2) / (1 - a' ^ 2)) * (K * T * (q : ℝ) ^ l * s) := by
          rw [e1]; ring
    exact mul_right_cancel₀ hpos.ne' e
  rw [hx'] at hR
  have h1 : 1 - a ^ 2 ≠ 0 := by linarith
  have h2 : 1 - (a ^ 2) ^ q ≠ 0 := by
    have : (a ^ 2) ^ q < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    linarith
  have e : (1 + a ^ 2) * (1 - (a ^ 2) ^ q) = q * (1 - a ^ 2) * (1 + (a ^ 2) ^ q) := by
    have hu : (1 + a ^ 2) / (1 - a ^ 2) * (1 - a ^ 2) = 1 + a ^ 2 := div_mul_cancel₀ _ h1
    have hv : (1 + (a ^ 2) ^ q) / (1 - (a ^ 2) ^ q) * (1 - (a ^ 2) ^ q) = 1 + (a ^ 2) ^ q :=
      div_mul_cancel₀ _ h2
    linear_combination (-(1 - (a ^ 2) ^ q)) * hu + ((1 - a ^ 2) * (1 - (a ^ 2) ^ q)) * hR +
      ((q : ℝ) * (1 - a ^ 2)) * hv
  have hlt := coth_ratio_lt hx0 hx1 hq
  linarith

end Pyramids
