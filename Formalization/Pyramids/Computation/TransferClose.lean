/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.SampledPoisson
import Pyramids.Computation.SubsamplingAlias
import Pyramids.Computation.SymbolBounds
import Pyramids.Price.ResolventInstances

/-!
# `prop:transfer-uniformly-close`: the transfer is uniformly close at every level

Blueprint: `blueprint/src/parts/07-computation.tex`, `prop:transfer-uniformly-close`. Phase 5,
wave 3b. The Poisson form of the sampled level is `sampledLevel_summable_poisson`
(`Computation/SampledPoisson.lean`).

**The route: second differences and a modulus, not Hessians and moments.** The proof of record
bounded `|a_n(Θ) - a_n(0)|` by the Hessian of `b_n = m Â_{n-1}` at the alias points, and that
Hessian by the second moment `M_{n-1}` of `A_{n-1}`, carried by a recursion obtained by
differentiating the alias sum. Here no series is differentiated:

* for a probability kernel `A` with real transfer `F`, the second difference is bounded by the
  modulus at the step, `|F(x + v) + F(x - v) - 2F(x)| ≤ 2(1 - F(v))`, and the first difference
  by `|F(x + v) - F(x)|² ≤ 2(1 - F(v))` (`gridFourier_second_diff_le`,
  `gridFourier_first_diff_sq_le`:
  `|e^{iy} - 1|² = 2 - 2cos y`, and Jensen for the probability `A`);
* the invariant carried from level to level is the modulus bound `1 - F_n(v) ≤ |v|²/ρ²` on `Π`
  (`Inv`), which plays the second moment's part (`1 - F(v) ≤ M|v|²/2`);
* `m = ρ²/(ρ² + D̃)` has explicit first and second differences in terms of those of `D̃`, a
  trigonometric polynomial with `|δD̃| ≤ 2(|v₁| + |v₂|)` and `|δ²D̃| ≤ 2|v|²`
  (`subsTildeD_first_diff_le`, `subsTildeD_second_diff_le`);
* the second difference of `b = mF` is `mδ²F + Fδ²m + δ₊mδ₊F + δ₋mδ₋F`, so
  `|δ²b(θ_r; Θ/q)| ≤ C|Θ|²` at every alias point (`second_diff_alias_le`), and as `a_n` is even,
  `a_n(Θ) - a_n(0) = ½∑_{r ≠ 0} δ²b(2πr/q; Θ/q)`.

The contraction and the source terms are those of the proof of record.
-/

namespace Pyramids

open Complex Finset

/-! ## Differences of the transfer of a probability kernel -/

theorem gphase_add_right (θ v : Fin d → ℝ) (n : Zd d) :
    gphase (θ + v) n = gphase θ n + gphase v n := by
  simp only [gphase, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem gphase_neg_right (θ : Fin d → ℝ) (n : Zd d) : gphase (-θ) n = -gphase θ n := by
  simp only [gphase, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- The real part of the transfer is the cosine series. -/
theorem re_gridFourier {A : Zd d → ℝ} (hA : Summable A) (v : Fin d → ℝ) :
    (gridFourier A v).re = ∑' n, A n * Real.cos (gphase v n) := by
  rw [gridFourier_eq, Complex.re_tsum (summable_fourier_term hA v)]
  refine tsum_congr fun n => ?_
  rw [re_ofReal_mul, exp_ofReal_mul_I_re]

theorem summable_mul_bounded {A : Zd d → ℝ} (hA : IsProbKernel A) {z : Zd d → ℝ} {C : ℝ}
    (hz : ∀ n, |z n| ≤ C) : Summable fun n => A n * z n :=
  Summable.of_norm_bounded (hA.2.1.mul_right C) fun n => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hA.1 n)]
    exact mul_le_mul_of_nonneg_left (hz n) (hA.1 n)

/-- **The second difference of a probability kernel's transfer is bounded by its modulus**:
`‖Â(x + v) + Â(x - v) - 2Â(x)‖ ≤ 2(1 - Re Â(v))`. -/
theorem gridFourier_second_diff_le {A : Zd d → ℝ} (hA : IsProbKernel A) (x v : Fin d → ℝ) :
    ‖gridFourier A (x + v) + gridFourier A (x - v) - 2 * gridFourier A x‖ ≤
      2 * (1 - (gridFourier A v).re) := by
  have hs : ∀ θ, Summable fun n => (A n : ℂ) * cexp ((gphase θ n : ℂ) * I) :=
    fun θ => summable_fourier_term hA.2.1 θ
  have key : gridFourier A (x + v) + gridFourier A (x - v) - 2 * gridFourier A x =
      ∑' n, (A n : ℂ) * cexp ((gphase x n : ℂ) * I) *
        ((2 * Real.cos (gphase v n) - 2 : ℝ) : ℂ) := by
    rw [gridFourier_eq, gridFourier_eq, gridFourier_eq, ← (hs (x + v)).tsum_add (hs (x - v)),
      ← tsum_mul_left, ← ((hs (x + v)).add (hs (x - v))).tsum_sub ((hs x).mul_left 2)]
    refine tsum_congr fun n => ?_
    rw [sub_eq_add_neg x v, gphase_add_right, gphase_add_right, gphase_neg_right]
    have hc : ((2 * Real.cos (gphase v n) - 2 : ℝ) : ℂ) =
        cexp ((gphase v n : ℂ) * I) + cexp ((-gphase v n : ℝ) * I) - 2 := by
      rw [ofReal_sub, ofReal_mul, ofReal_cos, Complex.cos, ofReal_neg]
      push_cast
      ring_nf
    rw [hc]
    push_cast
    simp only [add_mul, Complex.exp_add]
    ring
  rw [key]
  have hle : ∀ n, ‖(A n : ℂ) * cexp ((gphase x n : ℂ) * I) * ((2 * Real.cos (gphase v n) - 2 : ℝ) :
      ℂ)‖ = A n * (2 - 2 * Real.cos (gphase v n)) := by
    intro n
    have hcn : 2 * Real.cos (gphase v n) - 2 ≤ 0 := by
      have := Real.cos_le_one (gphase v n); linarith
    rw [norm_mul, norm_mul, norm_cexp_gphase, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (hA.1 n), Real.norm_eq_abs, abs_of_nonpos hcn]
    ring
  have hs2 : Summable fun n => A n * (2 - 2 * Real.cos (gphase v n)) :=
    summable_mul_bounded hA (C := 4) fun n => by
      rw [abs_le]; constructor <;> linarith [Real.cos_le_one (gphase v n),
        Real.neg_one_le_cos (gphase v n)]
  calc _ ≤ ∑' n, ‖(A n : ℂ) * cexp ((gphase x n : ℂ) * I) *
        ((2 * Real.cos (gphase v n) - 2 : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm (hs2.congr fun n => (hle n).symm)
    _ = ∑' n, A n * (2 - 2 * Real.cos (gphase v n)) := tsum_congr hle
    _ = 2 * (1 - (gridFourier A v).re) := by
        have hc : Summable fun n => A n * Real.cos (gphase v n) :=
          summable_mul_bounded hA (C := 1) fun n => Real.abs_cos_le_one _
        rw [re_gridFourier hA.2.1, ← hA.2.2, mul_sub, ← tsum_mul_left, ← tsum_mul_left,
          ← (hA.2.1.mul_left 2).tsum_sub (hc.mul_left 2)]
        exact tsum_congr fun n => by ring

/-- **The first difference, squared, is bounded by the modulus**:
`‖Â(x + v) - Â(x)‖² ≤ 2(1 - Re Â(v))` (Jensen's inequality for the probability `A`). -/
theorem gridFourier_first_diff_sq_le {A : Zd d → ℝ} (hA : IsProbKernel A) (x v : Fin d → ℝ) :
    ‖gridFourier A (x + v) - gridFourier A x‖ ^ 2 ≤ 2 * (1 - (gridFourier A v).re) := by
  set z : Zd d → ℝ := fun n => ‖cexp ((gphase v n : ℂ) * I) - 1‖ with hz
  have hz0 : ∀ n, 0 ≤ z n := fun n => norm_nonneg _
  have hz2 : ∀ n, |z n| ≤ 2 := fun n => by
    rw [abs_of_nonneg (hz0 n)]
    calc z n ≤ ‖cexp ((gphase v n : ℂ) * I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_cexp_gphase, norm_one]; norm_num
  have hzsq : ∀ n, z n ^ 2 = 2 - 2 * Real.cos (gphase v n) := fun n => by
    rw [hz]
    simp only
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, one_re, one_im, sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq (gphase v n)]
  have hs1 : Summable fun n => A n * z n := summable_mul_bounded hA hz2
  have hs2 : Summable fun n => A n * z n ^ 2 := summable_mul_bounded hA (C := 4) fun n => by
    rw [abs_of_nonneg (sq_nonneg _)]
    have := hz2 n
    rw [abs_of_nonneg (hz0 n)] at this
    nlinarith [hz0 n]
  set μ := ∑' n, A n * z n
  -- the difference is bounded by the mean of `z`
  have hd : ‖gridFourier A (x + v) - gridFourier A x‖ ≤ μ := by
    rw [gridFourier_eq, gridFourier_eq, ← (summable_fourier_term hA.2.1 (x + v)).tsum_sub
      (summable_fourier_term hA.2.1 x)]
    have hle : ∀ n, ‖(A n : ℂ) * cexp ((gphase (x + v) n : ℂ) * I) -
        (A n : ℂ) * cexp ((gphase x n : ℂ) * I)‖ = A n * z n := fun n => by
      rw [gphase_add_right, ofReal_add, add_mul, Complex.exp_add, ← mul_sub, ← mul_sub_one,
        norm_mul, norm_mul, norm_cexp_gphase, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (hA.1 n)]
    calc _ ≤ ∑' n, ‖(A n : ℂ) * cexp ((gphase (x + v) n : ℂ) * I) -
          (A n : ℂ) * cexp ((gphase x n : ℂ) * I)‖ :=
          norm_tsum_le_tsum_norm (hs1.congr fun n => (hle n).symm)
      _ = μ := tsum_congr hle
  -- Jensen: `μ² ≤ ∑ A z²`
  have hJ : μ ^ 2 ≤ ∑' n, A n * z n ^ 2 := by
    have h0 : 0 ≤ ∑' n, A n * (z n - μ) ^ 2 :=
      tsum_nonneg fun n => mul_nonneg (hA.1 n) (sq_nonneg _)
    have e : ∑' n, A n * (z n - μ) ^ 2 = ∑' n, A n * z n ^ 2 - μ ^ 2 := by
      have e1 : ∀ n, A n * (z n - μ) ^ 2 = A n * z n ^ 2 - 2 * μ * (A n * z n) + μ ^ 2 * A n :=
        fun n => by ring
      simp_rw [e1]
      rw [(hs2.sub (hs1.mul_left _)).tsum_add (hA.2.1.mul_left _), hs2.tsum_sub (hs1.mul_left _),
        tsum_mul_left, tsum_mul_left, hA.2.2]
      ring
    linarith
  have hX : ∑' n, A n * z n ^ 2 = 2 * (1 - (gridFourier A v).re) := by
    have hc : Summable fun n => A n * Real.cos (gphase v n) :=
      summable_mul_bounded hA (C := 1) fun n => Real.abs_cos_le_one _
    simp_rw [hzsq]
    rw [re_gridFourier hA.2.1, ← hA.2.2, mul_sub, ← tsum_mul_left, ← tsum_mul_left,
      ← (hA.2.1.mul_left 2).tsum_sub (hc.mul_left 2)]
    exact tsum_congr fun n => by ring
  have hμ0 : 0 ≤ μ := tsum_nonneg fun n => mul_nonneg (hA.1 n) (hz0 n)
  calc _ ≤ μ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
    _ ≤ _ := hJ.trans hX.le

/-- **The transfer is `2π`-periodic** in each coordinate. -/
theorem gridFourier_periodic (A : Zd d → ℝ) (θ : Fin d → ℝ) (k : Zd d) :
    gridFourier A (fun j => θ j + 2 * Real.pi * k j) = gridFourier A θ := by
  rw [gridFourier_eq, gridFourier_eq]
  refine tsum_congr fun n => ?_
  congr 1
  have e : gphase (fun j => θ j + 2 * Real.pi * k j) n = gphase θ n + (∑ j, n j * k j : ℤ) *
      (2 * Real.pi) := by
    simp only [gphase, mul_add, Finset.sum_add_distrib]
    push_cast
    rw [Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, ofReal_add, add_mul, Complex.exp_add]
  push_cast
  rw [show ((∑ j, (n j : ℂ) * (k j : ℂ)) * (2 * Real.pi) * I) =
    ((∑ j, n j * k j : ℤ) : ℂ) * (2 * Real.pi * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem gridFourier_zero_eq_one {A : Zd d → ℝ} (hA : IsProbKernel A) : gridFourier A 0 = 1 := by
  rw [gridFourier_eq]
  simp only [gphase, Pi.zero_apply, mul_zero, Finset.sum_const_zero, ofReal_zero, zero_mul,
    Complex.exp_zero, mul_one]
  rw [← ofReal_tsum, hA.2.2, ofReal_one]

/-! ## Differences of the symbol `D̃` and of the transfer `m` -/

theorem gcos_diff_le (y a : ℝ) : |gcos y - gcos a| ≤ 2 * |y - a| := by
  unfold gcos
  have h := Real.abs_cos_sub_cos_le y a
  rw [show 2 - 2 * Real.cos y - (2 - 2 * Real.cos a) = -2 * (Real.cos y - Real.cos a) by ring,
    abs_mul, abs_neg, abs_two]
  linarith

theorem gcos_second_diff_le (a b : ℝ) :
    |gcos (a + b) + gcos (a - b) - 2 * gcos a| ≤ 2 * b ^ 2 := by
  have e : gcos (a + b) + gcos (a - b) - 2 * gcos a = 4 * Real.cos a * (1 - Real.cos b) := by
    unfold gcos; rw [Real.cos_add, Real.cos_sub]; ring
  have h1 : 0 ≤ 1 - Real.cos b := by linarith [Real.cos_le_one b]
  have h2 : 1 - Real.cos b ≤ b ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := b)]
  rw [e, abs_mul, abs_mul, abs_of_nonneg h1, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h3 := Real.abs_cos_le_one a
  calc 4 * |Real.cos a| * (1 - Real.cos b) ≤ 4 * 1 * (b ^ 2 / 2) :=
        mul_le_mul (by linarith) h2 h1 (by norm_num)
    _ = 2 * b ^ 2 := by ring

theorem subsTildeD_nonneg (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    0 ≤ subsTildeD s h θ :=
  le_trans (by have := gcos_nonneg (θ 0); have := gcos_nonneg (θ 1); positivity)
    (subsTildeD_ge_gcos s hh θ)

/-- `|D̃(x + v) - D̃(x)| ≤ 2(|v₁| + |v₂|)`. -/
theorem subsTildeD_first_diff_le (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (x v : Fin 2 → ℝ) :
    |subsTildeD s h (x + v) - subsTildeD s h x| ≤ 2 * (|v 0| + |v 1|) := by
  have g0 := abs_le.1 (gcos_diff_le (x 0 + v 0) (x 0))
  have g1 := abs_le.1 (gcos_diff_le (x 1 + v 1) (x 1))
  simp only [add_sub_cancel_left] at g0 g1
  cases s
  · rw [subsTildeD_five hh, subsTildeD_five hh, abs_le]
    simp only [Pi.add_apply]
    constructor <;> linarith
  · rw [subsTildeD_nine_weights hh, subsTildeD_nine_weights hh, abs_le]
    simp only [Pi.add_apply]
    have gp := abs_le.1 (gcos_diff_le (x 0 + v 0 + (x 1 + v 1)) (x 0 + x 1))
    have gm := abs_le.1 (gcos_diff_le (x 0 + v 0 - (x 1 + v 1)) (x 0 - x 1))
    rw [show x 0 + v 0 + (x 1 + v 1) - (x 0 + x 1) = v 0 + v 1 by ring] at gp
    rw [show x 0 + v 0 - (x 1 + v 1) - (x 0 - x 1) = v 0 - v 1 by ring] at gm
    have a1 := abs_add_le (v 0) (v 1)
    have a2 := abs_sub (v 0) (v 1)
    constructor <;> linarith

/-- `|D̃(x + v) + D̃(x - v) - 2D̃(x)| ≤ 2|v|²`. -/
theorem subsTildeD_second_diff_le (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (x v : Fin 2 → ℝ) :
    |subsTildeD s h (x + v) + subsTildeD s h (x - v) - 2 * subsTildeD s h x| ≤
      2 * (v 0 ^ 2 + v 1 ^ 2) := by
  have g0 := abs_le.1 (gcos_second_diff_le (x 0) (v 0))
  have g1 := abs_le.1 (gcos_second_diff_le (x 1) (v 1))
  cases s
  · rw [subsTildeD_five hh, subsTildeD_five hh, subsTildeD_five hh, abs_le]
    simp only [Pi.add_apply, Pi.sub_apply]
    constructor <;> linarith
  · rw [subsTildeD_nine_weights hh, subsTildeD_nine_weights hh, subsTildeD_nine_weights hh, abs_le]
    simp only [Pi.add_apply, Pi.sub_apply]
    have gp := abs_le.1 (gcos_second_diff_le (x 0 + x 1) (v 0 + v 1))
    have gm := abs_le.1 (gcos_second_diff_le (x 0 - x 1) (v 0 - v 1))
    rw [show x 0 + x 1 + (v 0 + v 1) = x 0 + v 0 + (x 1 + v 1) by ring,
      show x 0 + x 1 - (v 0 + v 1) = x 0 - v 0 + (x 1 - v 1) by ring] at gp
    rw [show x 0 - x 1 + (v 0 - v 1) = x 0 + v 0 - (x 1 + v 1) by ring,
      show x 0 - x 1 - (v 0 - v 1) = x 0 - v 0 - (x 1 - v 1) by ring] at gm
    have e : (v 0 + v 1) ^ 2 + (v 0 - v 1) ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2) := by ring
    constructor <;> nlinarith

/-- The first difference of `P ↦ r/(r + P)`, for `P, Z ≥ c > 0`. -/
theorem frac_first_diff_le {r P Z c : ℝ} (hr : 0 < r) (hc : 0 < c) (hP : c ≤ P) (hZ : c ≤ Z) :
    |r / (r + P) - r / (r + Z)| ≤ r * |P - Z| / c ^ 2 := by
  have hP' : 0 < r + P := by linarith
  have hZ' : 0 < r + Z := by linarith
  have e : r / (r + P) - r / (r + Z) = r * (Z - P) / ((r + P) * (r + Z)) := by
    field_simp; ring
  rw [e, abs_div, abs_mul, abs_of_pos hr, abs_of_pos (mul_pos hP' hZ'), abs_sub_comm]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- The second difference of `P ↦ r/(r + P)`, for `P, M, Z ≥ c > 0`. -/
theorem frac_second_diff_le {r P M Z c : ℝ} (hr : 0 < r) (hc : 0 < c) (hP : c ≤ P) (hM : c ≤ M)
    (hZ : c ≤ Z) :
    |r / (r + P) + r / (r + M) - 2 * (r / (r + Z))| ≤
      r * (|P + M - 2 * Z| / c ^ 2 + 2 * (|P - Z| * |M - Z|) / c ^ 3) := by
  have hP' : 0 < r + P := by linarith
  have hM' : 0 < r + M := by linarith
  have hZ' : 0 < r + Z := by linarith
  have e : r / (r + P) + r / (r + M) - 2 * (r / (r + Z)) =
      -(r * ((r + Z) * (P + M - 2 * Z) + 2 * ((P - Z) * (M - Z)))) /
        ((r + P) * (r + M) * (r + Z)) := by
    field_simp; ring
  have hD : 0 < (r + P) * (r + M) * (r + Z) := by positivity
  rw [e, abs_div, abs_neg, abs_of_pos hD, abs_mul, abs_of_pos hr]
  have hX : |(r + Z) * (P + M - 2 * Z) + 2 * ((P - Z) * (M - Z))| ≤
      (r + Z) * |P + M - 2 * Z| + 2 * (|P - Z| * |M - Z|) := by
    calc _ ≤ |(r + Z) * (P + M - 2 * Z)| + |2 * ((P - Z) * (M - Z))| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_mul, abs_of_pos hZ', abs_two]
  have hPM : c ^ 2 ≤ (r + P) * (r + M) := by nlinarith
  have hPMZ : c ^ 3 ≤ (r + P) * (r + M) * (r + Z) := by
    have : c ^ 3 = c ^ 2 * c := by ring
    rw [this]; exact mul_le_mul hPM (by linarith) hc.le (by positivity)
  calc r * |(r + Z) * (P + M - 2 * Z) + 2 * ((P - Z) * (M - Z))| / ((r + P) * (r + M) * (r + Z))
      ≤ r * ((r + Z) * |P + M - 2 * Z| + 2 * (|P - Z| * |M - Z|)) /
          ((r + P) * (r + M) * (r + Z)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX hr.le) hD.le
    _ = r * (|P + M - 2 * Z| / ((r + P) * (r + M)) +
          2 * (|P - Z| * |M - Z|) / ((r + P) * (r + M) * (r + Z))) := by
        field_simp
    _ ≤ r * (|P + M - 2 * Z| / c ^ 2 + 2 * (|P - Z| * |M - Z|) / c ^ 3) := by
        gcongr

/-- `2|x||y| ≤ x²/a + ay²` for `a > 0`. -/
theorem two_mul_abs_le {x y a : ℝ} (ha : 0 < a) : 2 * (|x| * |y|) ≤ x ^ 2 / a + a * y ^ 2 := by
  have h := sq_nonneg (|x| - a * |y|)
  have e : (|x| - a * |y|) ^ 2 = x ^ 2 - 2 * a * (|x| * |y|) + a ^ 2 * y ^ 2 := by
    rw [sub_sq, mul_pow, sq_abs, sq_abs]; ring
  rw [div_add' _ _ _ ha.ne', le_div_iff₀ ha]
  nlinarith [e, h]

/-! ## The transfer `m` -/

section Transfer

variable {s : PlaneStencil} {h t : ℝ}

theorem subsTransfer_eq (s : PlaneStencil) (h t : ℝ) (θ : Fin 2 → ℝ) :
    subsTransfer s h t θ = (h / t) ^ 2 / ((h / t) ^ 2 + subsTildeD s h θ) := rfl

theorem subsTransfer_pos (hh : 0 < h) (ht : 0 < t) (θ : Fin 2 → ℝ) : 0 < subsTransfer s h t θ := by
  have := subsTildeD_nonneg s hh.ne' θ
  rw [subsTransfer_eq]; positivity

theorem subsTransfer_le_one (hh : 0 < h) (ht : 0 < t) (θ : Fin 2 → ℝ) :
    subsTransfer s h t θ ≤ 1 := by
  have := subsTildeD_nonneg s hh.ne' θ
  rw [subsTransfer_eq, div_le_one (by positivity)]; linarith

theorem subsTransfer_le_of_le (hh : 0 < h) (ht : 0 < t) {c : ℝ} (hc : 0 < c) {θ : Fin 2 → ℝ}
    (hθ : c ≤ subsTildeD s h θ) : subsTransfer s h t θ ≤ (h / t) ^ 2 / c := by
  rw [subsTransfer_eq]
  exact div_le_div_of_nonneg_left (by positivity) hc (by nlinarith [sq_nonneg (h / t)])

/-- `1 - m(θ) ≤ |θ|²/ρ²`, from `D̃ ≤ |θ|²`. -/
theorem one_sub_subsTransfer_le (hh : 0 < h) (ht : 0 < t) (θ : Fin 2 → ℝ) :
    1 - subsTransfer s h t θ ≤ (θ 0 ^ 2 + θ 1 ^ 2) / (h / t) ^ 2 := by
  have hD := subsTildeD_nonneg s hh.ne' θ
  have hT := (subsampling_symbol_bounds_2 s hh θ).1
  have hr : 0 < (h / t) ^ 2 := by positivity
  rw [subsTransfer_eq, one_sub_div (by positivity), add_sub_cancel_left,
    div_le_div_iff₀ (by positivity) hr]
  nlinarith

end Transfer

/-! ## The alias sum of a level -/

/-- **The good transfers**: the real transfer `F` of a probability kernel, even, with the modulus
bound `1 - F(v) ≤ |v|²/ρ²` on `Π`. -/
structure IsGoodTransfer (ρ : ℝ) (F : (Fin 2 → ℝ) → ℝ) : Prop where
  abs_le : ∀ θ, |F θ| ≤ 1
  second : ∀ x v, |F (x + v) + F (x - v) - 2 * F x| ≤ 2 * (1 - F v)
  first : ∀ x v, (F (x + v) - F x) ^ 2 ≤ 2 * (1 - F v)
  even : ∀ θ, F (-θ) = F θ
  periodic : ∀ θ (k : Zd 2), F (fun j => θ j + 2 * Real.pi * k j) = F θ
  modulus : ∀ v ∈ phaseBox, 1 - F v ≤ (v 0 ^ 2 + v 1 ^ 2) / ρ ^ 2

/-- The transfer of a probability kernel, when real and even with the modulus bound, is good. -/
theorem isGoodTransfer_of {A : Zd 2 → ℝ} (hA : IsProbKernel A) {F : (Fin 2 → ℝ) → ℝ}
    (hF : ∀ θ, gridFourier A θ = (F θ : ℂ)) (he : ∀ θ, F (-θ) = F θ) {ρ : ℝ}
    (hm : ∀ v ∈ phaseBox, 1 - F v ≤ (v 0 ^ 2 + v 1 ^ 2) / ρ ^ 2) : IsGoodTransfer ρ F where
  abs_le θ := by
    have := norm_gridFourier_le hA θ
    rwa [hF, Complex.norm_real, Real.norm_eq_abs] at this
  second x v := by
    have := gridFourier_second_diff_le hA x v
    rwa [hF, hF, hF, hF, ofReal_re, ← ofReal_ofNat, ← ofReal_mul, ← ofReal_add, ← ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at this
  first x v := by
    have := gridFourier_first_diff_sq_le hA x v
    rwa [hF, hF, hF, ofReal_re, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs] at this
  even := he
  periodic θ k := by
    have := gridFourier_periodic A θ k
    rw [hF, hF] at this
    exact_mod_cast this
  modulus := hm

/-- `b := mF`, the transfer of `κ_t * A` when `A` has transfer `F`. -/
noncomputable def aliasB (s : PlaneStencil) (h t : ℝ) (F : (Fin 2 → ℝ) → ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  subsTransfer s h t θ * F θ

/-- `a(Θ) := ∑_{r ≠ 0} b(θ_r)`. -/
noncomputable def aliasA (s : PlaneStencil) (h t : ℝ) (q : ℕ) (F : (Fin 2 → ℝ) → ℝ)
    (Θ : Fin 2 → ℝ) : ℝ :=
  ∑ r ∈ (aliasReps q).erase 0, aliasB s h t F (aliasPt q Θ r)

/-- The constant of the alias points, `D̃(θ_r) ≥ 8/(3q²)`. -/
noncomputable def aliasC (q : ℕ) : ℝ := 8 / (3 * (q : ℝ) ^ 2)

/-- The constant of the second difference of `b` at an alias point. -/
noncomputable def diffC (c : ℝ) : ℝ := 2 / c + 2 / c ^ 2 + 16 / c ^ 3 + 8 / c ^ 4 + 2

theorem card_aliasReps (q : ℕ) : ((aliasReps q).card : ℝ) = (q : ℝ) ^ 2 := by
  rw [aliasReps, Fintype.card_piFinset]
  simp [Int.card_Ico, sq]

theorem card_aliasReps_erase_le (q : ℕ) : (((aliasReps q).erase 0).card : ℝ) ≤ (q : ℝ) ^ 2 := by
  rw [← card_aliasReps]
  exact_mod_cast Finset.card_erase_le

theorem neg_mem_phaseBox {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) : -Θ ∈ phaseBox := by
  intro i _
  obtain ⟨h1, h2⟩ := hΘ i (Set.mem_univ i)
  exact ⟨by simp only [Pi.neg_apply]; linarith, by simp only [Pi.neg_apply]; linarith⟩

theorem zero_mem_phaseBox : (0 : Fin 2 → ℝ) ∈ phaseBox := fun _ _ => zero_mem_Icc_neg_pi

theorem smul_mem_phaseBox {q : ℕ} (hq : 1 ≤ q) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    (q : ℝ)⁻¹ • Θ ∈ phaseBox := by
  intro i _
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h := abs_le_pi_of_mem_phaseBox hΘ i
  have : |(q : ℝ)⁻¹ * Θ i| ≤ Real.pi := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (q : ℝ)⁻¹ * |Θ i| ≤ 1 * |Θ i| :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hqR) (abs_nonneg _)
      _ ≤ Real.pi := by linarith
  have h2 := abs_le.1 this
  simpa only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] using h2

theorem aliasPt_eq_add (q : ℕ) (Θ : Fin 2 → ℝ) (r : Zd 2) :
    aliasPt q Θ r = aliasPt q 0 r + (q : ℝ)⁻¹ • Θ := by
  funext i; simp only [aliasPt, Pi.zero_apply, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem aliasPt_neg_eq_sub (q : ℕ) (Θ : Fin 2 → ℝ) (r : Zd 2) :
    aliasPt q (-Θ) r = aliasPt q 0 r - (q : ℝ)⁻¹ • Θ := by
  funext i; simp only [aliasPt, Pi.neg_apply, Pi.zero_apply, zero_add, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

section Alias

variable {s : PlaneStencil} {h t : ℝ} {q : ℕ} {F : (Fin 2 → ℝ) → ℝ}

/-- **The second difference of `b` at a point where `D̃ ≥ c`**:
`|b(x + v) + b(x - v) - 2b(x)| ≤ C(c)|v|²`, for `ρ ≤ 1` and `v ∈ Π`. -/
theorem second_diff_aliasB_le (hh : 0 < h) (ht : 0 < t) (hρ1 : h / t ≤ 1)
    (hF : IsGoodTransfer (h / t) F) {c : ℝ} (hc : 0 < c) {x v : Fin 2 → ℝ}
    (hx : c ≤ subsTildeD s h x) (hxp : c ≤ subsTildeD s h (x + v))
    (hxm : c ≤ subsTildeD s h (x - v)) (hv : v ∈ phaseBox) :
    |aliasB s h t F (x + v) + aliasB s h t F (x - v) - 2 * aliasB s h t F x| ≤
      diffC c * (v 0 ^ 2 + v 1 ^ 2) := by
  set ρ := h / t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hr : 0 < ρ ^ 2 := by positivity
  set V := v 0 ^ 2 + v 1 ^ 2 with hV
  set ℓ := |v 0| + |v 1| with hℓ
  have hℓV : ℓ ^ 2 ≤ 2 * V := by
    have := sq_nonneg (|v 0| - |v 1|)
    nlinarith [sq_abs (v 0), sq_abs (v 1)]
  have hV0 : 0 ≤ V := by positivity
  set mp := subsTransfer s h t (x + v)
  set mm := subsTransfer s h t (x - v)
  set m0 := subsTransfer s h t x
  set Fp := F (x + v)
  set Fm := F (x - v)
  set F0 := F x
  have e : aliasB s h t F (x + v) + aliasB s h t F (x - v) - 2 * aliasB s h t F x =
      m0 * (Fp + Fm - 2 * F0) + F0 * (mp + mm - 2 * m0) + (mp - m0) * (Fp - F0) +
        (mm - m0) * (Fm - F0) := by
    simp only [aliasB]; ring
  -- the pieces
  have hm0 : m0 ≤ ρ ^ 2 / c := subsTransfer_le_of_le hh ht hc hx
  have hm00 : 0 ≤ m0 := (subsTransfer_pos hh ht x).le
  have hmod : 2 * (1 - F v) ≤ 2 * V / ρ ^ 2 := by
    have := hF.modulus v hv; rw [mul_div_assoc]; linarith
  have hΔF : |Fp + Fm - 2 * F0| ≤ 2 * V / ρ ^ 2 := (hF.second x v).trans hmod
  have hδp := subsTildeD_first_diff_le s hh.ne' x v
  have hδm := subsTildeD_first_diff_le s hh.ne' x (-v)
  simp only [Pi.neg_apply, abs_neg, ← sub_eq_add_neg] at hδm
  have hΔD := subsTildeD_second_diff_le s hh.ne' x v
  have hΔm : |mp + mm - 2 * m0| ≤ ρ ^ 2 * (2 * V / c ^ 2 + 16 * V / c ^ 3) := by
    have h1 := frac_second_diff_le hr hc hxp hxm hx
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hr.le)
    have h2 : |subsTildeD s h (x + v) - subsTildeD s h x| * |subsTildeD s h (x - v) -
        subsTildeD s h x| ≤ 8 * V := by
      calc _ ≤ (2 * ℓ) * (2 * ℓ) := mul_le_mul hδp hδm (abs_nonneg _) (by positivity)
        _ ≤ 8 * V := by nlinarith
    have h3 : |subsTildeD s h (x + v) + subsTildeD s h (x - v) - 2 * subsTildeD s h x| / c ^ 2 ≤
        2 * V / c ^ 2 := div_le_div_of_nonneg_right hΔD (by positivity)
    have h4 : 2 * (|subsTildeD s h (x + v) - subsTildeD s h x| * |subsTildeD s h (x - v) -
        subsTildeD s h x|) / c ^ 3 ≤ 16 * V / c ^ 3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact add_le_add h3 h4
  have hδmp : |mp - m0| ≤ ρ ^ 2 * (2 * ℓ) / c ^ 2 :=
    (frac_first_diff_le hr hc hxp hx).trans (by gcongr)
  have hδmm : |mm - m0| ≤ ρ ^ 2 * (2 * ℓ) / c ^ 2 :=
    (frac_first_diff_le hr hc hxm hx).trans (by gcongr)
  have hδFp : (Fp - F0) ^ 2 ≤ 2 * V / ρ ^ 2 := (hF.first x v).trans hmod
  have hδFm : (Fm - F0) ^ 2 ≤ 2 * V / ρ ^ 2 := by
    have h1 := hF.first x (-v)
    rw [hF.even, ← sub_eq_add_neg] at h1
    exact h1.trans hmod
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  -- the cross terms
  have hcross : ∀ {μ φ : ℝ}, |μ| ≤ ρ ^ 2 * (2 * ℓ) / c ^ 2 → φ ^ 2 ≤ 2 * V / ρ ^ 2 →
      |μ * φ| ≤ (4 / c ^ 4 + 1) * V := by
    intro μ φ hμ hφ
    have h2 := two_mul_abs_le (x := μ) (y := φ) (pow_pos hρ0 3)
    have hA : μ ^ 2 / ρ ^ 3 ≤ 8 * ρ * V / c ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc μ ^ 2 = |μ| ^ 2 := (sq_abs _).symm
        _ ≤ (ρ ^ 2 * (2 * ℓ) / c ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hμ 2
        _ = ρ ^ 4 / c ^ 4 * (4 * ℓ ^ 2) := by ring
        _ ≤ ρ ^ 4 / c ^ 4 * (4 * (2 * V)) := by gcongr
        _ = 8 * ρ * V / c ^ 4 * ρ ^ 3 := by ring
    have hB : ρ ^ 3 * φ ^ 2 ≤ 2 * ρ * V := by
      calc ρ ^ 3 * φ ^ 2 ≤ ρ ^ 3 * (2 * V / ρ ^ 2) := by gcongr
        _ = 2 * ρ * V := by field_simp
    rw [abs_mul]
    have h4 : 2 * (|μ| * |φ|) ≤ ρ * (2 * ((4 / c ^ 4 + 1) * V)) := by
      have h5 := h2.trans (add_le_add hA hB)
      have e : 8 * ρ * V / c ^ 4 + 2 * ρ * V = ρ * (2 * ((4 / c ^ 4 + 1) * V)) := by ring
      linarith
    have h5 : ρ * ((4 / c ^ 4 + 1) * V) ≤ (4 / c ^ 4 + 1) * V :=
      mul_le_of_le_one_left (by positivity) hρ1
    linarith
  have hT1 : |m0 * (Fp + Fm - 2 * F0)| ≤ 2 / c * V := by
    rw [abs_mul, abs_of_nonneg hm00]
    calc m0 * |Fp + Fm - 2 * F0| ≤ ρ ^ 2 / c * (2 * V / ρ ^ 2) :=
          mul_le_mul hm0 hΔF (abs_nonneg _) (by positivity)
      _ = 2 / c * V := by field_simp
  have hT2 : |F0 * (mp + mm - 2 * m0)| ≤ (2 / c ^ 2 + 16 / c ^ 3) * V := by
    rw [abs_mul]
    calc |F0| * |mp + mm - 2 * m0| ≤ 1 * (ρ ^ 2 * (2 * V / c ^ 2 + 16 * V / c ^ 3)) :=
          mul_le_mul (hF.abs_le x) hΔm (abs_nonneg _) zero_le_one
      _ ≤ 1 * (1 * (2 * V / c ^ 2 + 16 * V / c ^ 3)) := by gcongr
      _ = (2 / c ^ 2 + 16 / c ^ 3) * V := by ring
  have hT3 := hcross hδmp hδFp
  have hT4 := hcross hδmm hδFm
  rw [e, diffC]
  calc _ ≤ |m0 * (Fp + Fm - 2 * F0)| + |F0 * (mp + mm - 2 * m0)| + |(mp - m0) * (Fp - F0)| +
        |(mm - m0) * (Fm - F0)| := by
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
          exact abs_add_le _ _
    _ ≤ 2 / c * V + (2 / c ^ 2 + 16 / c ^ 3) * V + (4 / c ^ 4 + 1) * V + (4 / c ^ 4 + 1) * V := by
        gcongr
    _ = _ := by ring

end Alias

section AliasSum

variable {s : PlaneStencil} {h t : ℝ} {q : ℕ} {F : (Fin 2 → ℝ) → ℝ}

theorem aliasC_pos (hq : 0 < q) : 0 < aliasC q := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold aliasC; positivity

theorem diffC_nonneg {c : ℝ} (hc : 0 < c) : 0 ≤ diffC c := by unfold diffC; positivity

/-- `|a(Θ)| ≤ q²ρ²/c` on `Π`. -/
theorem aliasA_abs_le (hh : 0 < h) (ht : 0 < t) (hq : 0 < q) (hF1 : ∀ θ, |F θ| ≤ 1)
    {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |aliasA s h t q F Θ| ≤ (q : ℝ) ^ 2 * ((h / t) ^ 2 / aliasC q) := by
  unfold aliasA
  have hterm : ∀ r ∈ (aliasReps q).erase 0, |aliasB s h t F (aliasPt q Θ r)| ≤
      (h / t) ^ 2 / aliasC q := by
    intro r hr
    have hm := subsTransfer_le_of_le (s := s) hh ht (aliasC_pos hq)
      (subsTildeD_aliasPt_ge s hh.ne' hq hΘ hr)
    rw [aliasB, abs_mul, abs_of_pos (subsTransfer_pos hh ht _)]
    calc _ ≤ subsTransfer s h t (aliasPt q Θ r) * 1 :=
          mul_le_mul_of_nonneg_left (hF1 _) (subsTransfer_pos hh ht _).le
      _ ≤ _ := by rw [mul_one]; exact hm
  calc _ ≤ ∑ r ∈ (aliasReps q).erase 0, |aliasB s h t F (aliasPt q Θ r)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ (aliasReps q).erase 0, (h / t) ^ 2 / aliasC q := Finset.sum_le_sum hterm
    _ = (((aliasReps q).erase 0).card : ℝ) * ((h / t) ^ 2 / aliasC q) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_aliasReps_erase_le q)
        (div_nonneg (sq_nonneg _) (aliasC_pos hq).le)

theorem aliasB_periodic (hh : 0 < h)
    (hFp : ∀ θ (k : Zd 2), F (fun j => θ j + 2 * Real.pi * k j) = F θ)
    (θ : Fin 2 → ℝ) (k : Zd 2) :
    aliasB s h t F (fun j => θ j + 2 * Real.pi * k j) = aliasB s h t F θ := by
  rw [aliasB, aliasB, subsTransfer_periodic s hh.ne', hFp]

theorem aliasB_neg (hh : 0 < h) (hFe : ∀ θ, F (-θ) = F θ) (θ : Fin 2 → ℝ) :
    aliasB s h t F (-θ) = aliasB s h t F θ := by
  rw [aliasB, aliasB, subsTransfer_neg s hh.ne', hFe]

/-- **`a` is even**, when `F` is even and periodic: `r ↦ -r` permutes the classes mod `q`. -/
theorem aliasA_neg (hh : 0 < h) (hq : 0 < q) (hFe : ∀ θ, F (-θ) = F θ)
    (hFp : ∀ θ (k : Zd 2), F (fun j => θ j + 2 * Real.pi * k j) = F θ) (Θ : Fin 2 → ℝ) :
    aliasA s h t q F (-Θ) = aliasA s h t q F Θ := by
  have hfull : ∀ Θ, aliasB s h t F ((q : ℝ)⁻¹ • Θ) + aliasA s h t q F Θ =
      ∑ r ∈ aliasReps q, aliasB s h t F (aliasPt q Θ r) := by
    intro Θ
    rw [aliasA, ← aliasPt_zero_right]
    exact Finset.add_sum_erase _ (fun r => aliasB s h t F (aliasPt q Θ r)) (zero_mem_aliasReps hq)
  have hper : ∀ r k : Zd 2, aliasB s h t F (aliasPt q Θ (r + (q : ℤ) • k)) =
      aliasB s h t F (aliasPt q Θ r) := fun r k => by
    rw [aliasPt_add_smul hq.ne', aliasB_periodic hh hFp]
  have e3 := sum_aliasReps_affine hq (fun r => aliasB s h t F (aliasPt q Θ r)) hper (c := -1)
    (by norm_num) 0
  have e4 : ∑ r ∈ aliasReps q, aliasB s h t F (aliasPt q (-Θ) r) =
      ∑ r ∈ aliasReps q, aliasB s h t F (aliasPt q Θ ((-1 : ℤ) • r + 0)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← aliasB_neg hh hFe]
    congr 1
    funext j
    simp only [aliasPt, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      add_zero]
    push_cast
    ring
  have e5 : aliasB s h t F ((q : ℝ)⁻¹ • -Θ) = aliasB s h t F ((q : ℝ)⁻¹ • Θ) := by
    rw [smul_neg, aliasB_neg hh hFe]
  have e1 := hfull (-Θ)
  have e2 := hfull Θ
  linarith

/-- **The increment of `a`**: `|a(Θ) - a(0)| ≤ C|Θ|²/2` on `Π`, `a` being even. -/
theorem aliasA_sub_le (hh : 0 < h) (ht : 0 < t) (hρ1 : h / t ≤ 1) (hq : 1 ≤ q)
    (hF : IsGoodTransfer (h / t) F) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |aliasA s h t q F Θ - aliasA s h t q F 0| ≤ diffC (aliasC q) / 2 * (Θ 0 ^ 2 + Θ 1 ^ 2) := by
  have hq0 : 0 < q := hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  set c := aliasC q
  have hc := aliasC_pos (q := q) hq0
  have heven := aliasA_neg (s := s) (t := t) hh hq0 hF.even hF.periodic Θ
  set v : Fin 2 → ℝ := (q : ℝ)⁻¹ • Θ with hv
  have e : aliasA s h t q F Θ - aliasA s h t q F 0 = 1 / 2 * ∑ r ∈ (aliasReps q).erase 0,
      (aliasB s h t F (aliasPt q 0 r + v) + aliasB s h t F (aliasPt q 0 r - v) -
        2 * aliasB s h t F (aliasPt q 0 r)) := by
    have h1 : aliasA s h t q F Θ - aliasA s h t q F 0 =
        1 / 2 * (aliasA s h t q F Θ + aliasA s h t q F (-Θ) - 2 * aliasA s h t q F 0) := by
      rw [heven]; ring
    rw [h1]
    congr 1
    simp only [aliasA]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [aliasPt_eq_add q Θ r, aliasPt_neg_eq_sub q Θ r]
  have hvbox : v ∈ phaseBox := smul_mem_phaseBox hq hΘ
  have hV : v 0 ^ 2 + v 1 ^ 2 = (Θ 0 ^ 2 + Θ 1 ^ 2) / (q : ℝ) ^ 2 := by
    simp only [hv, Pi.smul_apply, smul_eq_mul]; field_simp
  have hterm : ∀ r ∈ (aliasReps q).erase 0,
      |aliasB s h t F (aliasPt q 0 r + v) + aliasB s h t F (aliasPt q 0 r - v) -
        2 * aliasB s h t F (aliasPt q 0 r)| ≤ diffC c * (v 0 ^ 2 + v 1 ^ 2) := by
    intro r hr
    have h0 := subsTildeD_aliasPt_ge s hh.ne' hq0 zero_mem_phaseBox hr
    have hp := subsTildeD_aliasPt_ge s hh.ne' hq0 hΘ hr
    have hm := subsTildeD_aliasPt_ge s hh.ne' hq0 (neg_mem_phaseBox hΘ) hr
    rw [aliasPt_eq_add q Θ r] at hp
    rw [aliasPt_neg_eq_sub q Θ r] at hm
    exact second_diff_aliasB_le hh ht hρ1 hF hc h0 hp hm hvbox
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have hD := diffC_nonneg hc
  calc 1 / 2 * |∑ r ∈ (aliasReps q).erase 0, (aliasB s h t F (aliasPt q 0 r + v) +
        aliasB s h t F (aliasPt q 0 r - v) - 2 * aliasB s h t F (aliasPt q 0 r))|
      ≤ 1 / 2 * ∑ r ∈ (aliasReps q).erase 0, diffC c * (v 0 ^ 2 + v 1 ^ 2) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = 1 / 2 * ((((aliasReps q).erase 0).card : ℝ) * (diffC c * (v 0 ^ 2 + v 1 ^ 2))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 / 2 * ((q : ℝ) ^ 2 * (diffC c * (v 0 ^ 2 + v 1 ^ 2))) := by
        gcongr; exact card_aliasReps_erase_le q
    _ = diffC c / 2 * (Θ 0 ^ 2 + Θ 1 ^ 2) := by
        rw [hV]; field_simp

end AliasSum

/-! ## The continuum side: the factor `i = 0`, the contraction, the source term -/

/-- **The weight** `w(Θ) := min(1, |Θ|²/ρ_q²)`. -/
noncomputable def levelWeight (h t : ℝ) (q : ℕ) (Θ : Fin 2 → ℝ) : ℝ :=
  min 1 ((Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)

theorem levelWeight_nonneg (h t : ℝ) (q : ℕ) (Θ : Fin 2 → ℝ) : 0 ≤ levelWeight h t q Θ :=
  le_min zero_le_one (by positivity)

/-- `𝒞_{n+1}(Θ) = (1 + |Θ|²/ρ_q²)⁻¹ 𝒞_n(Θ/q)`. -/
theorem continuumTransfer_succ {h t : ℝ} {q : ℕ} (hq : q ≠ 0) (n : ℕ) (Θ : Fin 2 → ℝ) :
    continuumTransfer h t q (n + 1) Θ =
      (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)⁻¹ *
        continuumTransfer h t q n ((q : ℝ)⁻¹ • Θ) := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  rw [continuumTransfer, Finset.prod_range_succ', mul_comm, continuumTransfer]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 2
    rw [show 2 * (i + 1) = 2 * i + 2 by ring, pow_add]
    field_simp

/-- `1 - ∏ᵢ (1 + xᵢ)⁻¹ ≤ ∑ᵢ xᵢ` for `xᵢ ≥ 0`. -/
theorem one_sub_prod_inv_le (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (n : ℕ) :
    0 ≤ ∏ i ∈ Finset.range n, (1 + x i)⁻¹ ∧ ∏ i ∈ Finset.range n, (1 + x i)⁻¹ ≤ 1 ∧
      1 - ∏ i ∈ Finset.range n, (1 + x i)⁻¹ ≤ ∑ i ∈ Finset.range n, x i := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h0, h1, h2⟩ := ih
    rw [Finset.prod_range_succ, Finset.sum_range_succ]
    have hx' := hx n
    have hi0 : 0 < (1 + x n)⁻¹ := inv_pos.2 (by linarith)
    have hi1 : (1 + x n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hi2 : 1 - (1 + x n)⁻¹ ≤ x n := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith
    refine ⟨mul_nonneg h0 hi0.le, mul_le_one₀ h1 hi0.le hi1, ?_⟩
    nlinarith

/-- `1 - 𝒞_n(Θ) ≤ 2w(Θ)`. -/
theorem one_sub_continuumTransfer_le {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q)
    (n : ℕ) (Θ : Fin 2 → ℝ) :
    1 - continuumTransfer h t q n Θ ≤ 2 * levelWeight h t q Θ := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set X := (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  set r : ℝ := ((q : ℝ) ^ 2)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 4 := by
    rw [hr, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hxi : ∀ i, (Θ 0 ^ 2 + Θ 1 ^ 2) / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * i)) = X * r ^ i := by
    intro i
    rw [hX, hr, inv_pow, ← pow_mul]
    field_simp
  obtain ⟨-, -, h2⟩ := one_sub_prod_inv_le (fun i => X * r ^ i) (fun i => by positivity) n
  have hgeom : ∑ i ∈ Finset.range n, r ^ i ≤ 2 := by
    have hg := geom_sum_mul r n
    have hpow : 0 ≤ r ^ n := by positivity
    have hS0 : 0 ≤ ∑ i ∈ Finset.range n, r ^ i := Finset.sum_nonneg fun i _ => by positivity
    nlinarith
  have hC : 1 - continuumTransfer h t q n Θ ≤ X * 2 := by
    rw [continuumTransfer]
    simp_rw [hxi]
    calc _ ≤ ∑ i ∈ Finset.range n, X * r ^ i := h2
      _ = X * ∑ i ∈ Finset.range n, r ^ i := by rw [Finset.mul_sum]
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left hgeom hX0
  have hC1 : 1 - continuumTransfer h t q n Θ ≤ 1 := by
    have := continuumTransfer_pos h t q n Θ; linarith
  rw [levelWeight]
  rcases le_total X 1 with hle | hle
  · rw [min_eq_right hle]; linarith
  · rw [min_eq_left hle]; linarith

/-- The constant of the plane symbol on `Π`: `D̃(θ) ≥ (8/(3π²))|θ|²` for both stencils. -/
noncomputable def planeC2 : ℝ := 8 / (3 * Real.pi ^ 2)

theorem planeC2_pos : 0 < planeC2 := by unfold planeC2; positivity

theorem subsTildeD_ge_planeC2 (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) {θ : Fin 2 → ℝ}
    (hθ : θ ∈ phaseBox) : planeC2 * (θ 0 ^ 2 + θ 1 ^ 2) ≤ subsTildeD s h θ := by
  have hπ := Real.pi_pos
  have hY : 0 ≤ θ 0 ^ 2 + θ 1 ^ 2 := by positivity
  cases s
  · refine le_trans ?_ ((subsTildeD_ge_on_phaseBox .five hh hθ).1 rfl)
    unfold planeC2
    have : 8 / (3 * Real.pi ^ 2) ≤ 4 / Real.pi ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    exact mul_le_mul_of_nonneg_right this hY
  · exact (subsTildeD_ge_on_phaseBox .nine hh hθ).2 rfl

/-- The contraction factor `c_* := max(1/4, (1 + c₂)⁻¹) < 1`. -/
noncomputable def contrC : ℝ := max (1 / 4) (1 + planeC2)⁻¹

theorem contrC_lt_one : contrC < 1 :=
  max_lt (by norm_num) (inv_lt_one_of_one_lt₀ (by linarith [planeC2_pos]))

theorem quarter_le_contrC : 1 / 4 ≤ contrC := le_max_left _ _

/-- **The contraction**: `m(Θ/q) w(Θ/q) ≤ c_* w(Θ)` on `Π`. -/
theorem contraction_le {s : PlaneStencil} {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q)
    {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    subsTransfer s h t ((q : ℝ)⁻¹ • Θ) * levelWeight h t q ((q : ℝ)⁻¹ • Θ) ≤
      contrC * levelWeight h t q Θ := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set ρ := h / t with hρ
  have hρ0 : 0 < ρ := by positivity
  set w := (q : ℝ)⁻¹ • Θ with hw
  have hwbox : w ∈ phaseBox := smul_mem_phaseBox (by omega) hΘ
  set X := (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hYw : w 0 ^ 2 + w 1 ^ 2 = X * ρ ^ 2 := by
    simp only [hw, hX, hρ, Pi.smul_apply, smul_eq_mul]; field_simp
  have hD := subsTildeD_ge_planeC2 s hh.ne' hwbox
  have hm : subsTransfer s h t w ≤ (1 + planeC2 * X)⁻¹ := by
    rw [subsTransfer_eq, ← hρ, hYw] at *
    rw [hYw] at hD
    rw [div_le_iff₀ (by have := subsTildeD_nonneg s hh.ne' w; positivity),
      inv_mul_eq_div, le_div_iff₀ (by have := planeC2_pos; positivity)]
    nlinarith [planeC2_pos]
  have hm1 : subsTransfer s h t w ≤ 1 := subsTransfer_le_one hh ht w
  have hm0 : 0 ≤ subsTransfer s h t w := (subsTransfer_pos hh ht w).le
  have hww : levelWeight h t q w = min 1 (X / (q : ℝ) ^ 2) := by
    rw [levelWeight]
    congr 1
    simp only [hw, hX, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hww, levelWeight, ← hX]
  rcases le_total X 1 with hle | hle
  · rw [min_eq_right hle]
    have h1 : X / (q : ℝ) ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    rw [min_eq_right h1]
    calc subsTransfer s h t w * (X / (q : ℝ) ^ 2) ≤ 1 * (X / 4) := by
          refine mul_le_mul hm1 ?_ (by positivity) zero_le_one
          exact div_le_div_of_nonneg_left hX0 (by norm_num) (by nlinarith)
      _ ≤ contrC * X := by nlinarith [quarter_le_contrC]
  · rw [min_eq_left hle, mul_one]
    calc subsTransfer s h t w * min 1 (X / (q : ℝ) ^ 2) ≤ (1 + planeC2 * X)⁻¹ * 1 :=
          mul_le_mul hm (min_le_left _ _) (le_min zero_le_one (by positivity))
            (by have := planeC2_pos; positivity)
      _ ≤ (1 + planeC2)⁻¹ := by
          rw [mul_one]
          exact inv_anti₀ (by linarith [planeC2_pos]) (by nlinarith [planeC2_pos])
      _ ≤ contrC := le_max_right _ _

/-- **The source term**: `|m(Θ/q) - (1 + |Θ|²/ρ_q²)⁻¹| ≤ ρ²w(Θ)/(12c₂)` on `Π`. -/
theorem source_le {s : PlaneStencil} {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 1 ≤ q)
    {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    |subsTransfer s h t ((q : ℝ)⁻¹ • Θ) - (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)⁻¹| ≤
      (h / t) ^ 2 / (12 * planeC2) * levelWeight h t q Θ := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set ρ := h / t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hr : 0 < ρ ^ 2 := by positivity
  set w := (q : ℝ)⁻¹ • Θ with hw
  have hwbox : w ∈ phaseBox := smul_mem_phaseBox hq hΘ
  set Y := w 0 ^ 2 + w 1 ^ 2 with hY
  have hY0 : 0 ≤ Y := by positivity
  set D := subsTildeD s h w with hDdef
  have hD0 : 0 ≤ D := subsTildeD_nonneg s hh.ne' w
  have hDc := subsTildeD_ge_planeC2 s hh.ne' hwbox
  obtain ⟨hT0, hT1⟩ := subsampling_symbol_bounds_2 s hh w
  have hc2 := planeC2_pos
  have hc0 : (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)⁻¹ = ρ ^ 2 / (ρ ^ 2 + Y) := by
    simp only [hY, hw, hρ, Pi.smul_apply, smul_eq_mul]
    field_simp
  have hX : (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2 = Y / ρ ^ 2 := by
    simp only [hY, hw, hρ, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [subsTransfer_eq, ← hρ, hc0, levelWeight, hX, ← hDdef]
  have e : ρ ^ 2 / (ρ ^ 2 + D) - ρ ^ 2 / (ρ ^ 2 + Y) =
      ρ ^ 2 * (Y - D) / ((ρ ^ 2 + D) * (ρ ^ 2 + Y)) := by
    field_simp; ring
  rw [e, abs_of_nonneg (by positivity)]
  -- `Y² ≤ Y(ρ² + D)/c₂`
  have hT : (Y - D) * (12 * planeC2) ≤ Y * (ρ ^ 2 + D) := by nlinarith
  have hkey : ρ ^ 2 * (Y - D) / ((ρ ^ 2 + D) * (ρ ^ 2 + Y)) ≤
      ρ ^ 2 / (12 * planeC2) * (Y / (ρ ^ 2 + Y)) := by
    rw [div_le_iff₀ (by positivity)]
    have : ρ ^ 2 / (12 * planeC2) * (Y / (ρ ^ 2 + Y)) * ((ρ ^ 2 + D) * (ρ ^ 2 + Y)) =
        ρ ^ 2 * (Y * (ρ ^ 2 + D)) / (12 * planeC2) := by field_simp
    rw [this, le_div_iff₀ (by positivity)]
    nlinarith
  refine hkey.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_min ?_ ?_
  · rw [div_le_one (by positivity)]; linarith
  · exact div_le_div_of_nonneg_left hY0 hr (by linarith)

/-! ## The levels, by induction -/

theorem isProbKernel_stencilKernel (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    IsProbKernel (stencilKernel s h t) := by
  cases s
  · exact isProbKernel_discreteHelmholtz (d := 2) (by norm_num) hh ht
  · exact isProbKernel_ninePointHelmholtz hh ht

/-- **One level of the algorithm on transfers.** If `A` is a probability kernel with real
transfer `F` and `1 + a(0) > 0`, the renormalized subsample of `κ_t * A` is a probability kernel
with transfer `(b(Θ/q) + a(Θ))/(1 + a(0))`. -/
theorem renorm_step {s : PlaneStencil} {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q)
    {A : Zd 2 → ℝ} (hA : IsProbKernel A) {F : (Fin 2 → ℝ) → ℝ}
    (hF : ∀ θ, gridFourier A θ = (F θ : ℂ)) (hmass : 0 < 1 + aliasA s h t q F 0) :
    IsProbKernel (renormSubsample q (kconv (stencilKernel s h t) A)) ∧
      ∀ Θ, gridFourier (renormSubsample q (kconv (stencilKernel s h t) A)) Θ =
        (((aliasB s h t F ((q : ℝ)⁻¹ • Θ) + aliasA s h t q F Θ) / (1 + aliasA s h t q F 0) : ℝ) :
          ℂ) := by
  have hq0 : 0 < q := by omega
  have hκ := isProbKernel_stencilKernel s hh ht
  set K := kconv (stencilKernel s h t) A with hKdef
  have hK : IsProbKernel K := isProbKernel_kconv hκ hA
  have hKf : ∀ θ, gridFourier K θ = (aliasB s h t F θ : ℂ) := fun θ => by
    rw [hKdef, gridFourier_kconv hκ.2.1 hA.2.1, gridFourier_stencilKernel s hh ht, hF, aliasB]
    push_cast; rfl
  have hF0 : F 0 = 1 := by
    have := gridFourier_zero_eq_one hA
    rw [hF] at this
    exact_mod_cast this
  have hb0 : aliasB s h t F 0 = 1 := by rw [aliasB, subsTransfer_zero s hh ht, hF0, one_mul]
  have hpt0 : aliasPt q 0 0 = 0 := by rw [aliasPt_zero_right, smul_zero]
  refine ⟨?_, fun Θ => ?_⟩
  · obtain ⟨hsub, -, hm⟩ := subsampling_alias hq hK.2.1
    have hsum : ∑ r ∈ aliasReps q, gridFourier K (aliasPt q 0 r) =
        ((1 + aliasA s h t q F 0 : ℝ) : ℂ) := by
      simp_rw [hKf]
      rw [← Finset.add_sum_erase _ _ (zero_mem_aliasReps hq0), hpt0, hb0, aliasA]
      push_cast; rfl
    rw [hsum] at hm
    have hM : ∑' j, K ((q : ℤ) • j) = ((q : ℝ) ^ 2)⁻¹ * (1 + aliasA s h t q F 0) := by
      have : ((∑' k, subsample q K k : ℝ) : ℂ) =
          ((((q : ℝ) ^ 2)⁻¹ * (1 + aliasA s h t q F 0) : ℝ) : ℂ) := by
        rw [hm]; push_cast; rfl
      exact_mod_cast this
    have hMpos : 0 < ∑' j, K ((q : ℤ) • j) := by rw [hM]; positivity
    refine ⟨fun k => mul_nonneg (inv_nonneg.2 hMpos.le) (hK.1 _), hsub.mul_left _, ?_⟩
    simp only [renormSubsample]
    rw [tsum_mul_left]
    exact inv_mul_cancel₀ hMpos.ne'
  · rw [gridFourier_renormSubsample hq hK.2.1 hKf Θ, aliasPt_zero_right, hpt0, hb0]
    rfl

section Levels

variable (s : PlaneStencil) (h t : ℝ) (q : ℕ)

/-- The real transfer `F_n` of the computed level `n`. -/
noncomputable def levelF (n : ℕ) (θ : Fin 2 → ℝ) : ℝ := (gridFourier (computedLevel s h t q n) θ).re

/-- **The invariant of level `n`**: a probability kernel with real, even transfer `F_n`, the
modulus bound `1 - F_n(v) ≤ |v|²/ρ²` on `Π`, and `|F_n - 𝒞_n| ≤ Lρ²w` on `Π`. -/
def LevelInv (L : ℝ) (n : ℕ) : Prop :=
  IsProbKernel (computedLevel s h t q n) ∧
    (∀ θ, gridFourier (computedLevel s h t q n) θ = (levelF s h t q n θ : ℂ)) ∧
    (∀ θ, levelF s h t q n (-θ) = levelF s h t q n θ) ∧
    (∀ v ∈ phaseBox, 1 - levelF s h t q n v ≤ (v 0 ^ 2 + v 1 ^ 2) / (h / t) ^ 2) ∧
    ∀ Θ ∈ phaseBox, |levelF s h t q n Θ - continuumTransfer h t q n Θ| ≤
      L * (h / t) ^ 2 * levelWeight h t q Θ

end Levels

theorem levelInv_zero (s : PlaneStencil) {h t : ℝ} (q : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    LevelInv s h t q L 0 := by
  have hT : ∀ θ, gridFourier (computedLevel s h t q 0) θ = 1 := fun θ => gridFourier_deltaZ θ
  have hF : ∀ θ, levelF s h t q 0 θ = 1 := fun θ => by rw [levelF, hT, one_re]
  refine ⟨isProbKernel_deltaZ, fun θ => by rw [hT, hF, ofReal_one], fun θ => by rw [hF, hF],
    fun v _ => by rw [hF, sub_self]; positivity, fun Θ _ => ?_⟩
  rw [hF, continuumTransfer, Finset.range_zero, Finset.prod_empty, sub_self, abs_zero]
  have := levelWeight_nonneg h t q Θ
  positivity

/-- The constants of the first statement, depending on `q` only. -/
noncomputable def massC (q : ℕ) : ℝ := (q : ℝ) ^ 2 / aliasC q

noncomputable def sourceC (q : ℕ) : ℝ :=
  1 / (12 * planeC2) + (diffC (aliasC q) / 2 * (q : ℝ) ^ 2 + 2 * massC q) + 2 * massC q

/-- `L := C₄/(N₀ - c_*)`, `N₀ := (1 + c_*)/2`. -/
noncomputable def transferL (q : ℕ) : ℝ := sourceC q / ((1 + contrC) / 2 - contrC)

theorem massC_pos {q : ℕ} (hq : 0 < q) : 0 < massC q := by
  have : (0 : ℝ) < q := by exact_mod_cast hq
  unfold massC; have := aliasC_pos hq; positivity

theorem sourceC_pos {q : ℕ} (hq : 0 < q) : 0 < sourceC q := by
  unfold sourceC
  have := massC_pos hq; have := diffC_nonneg (aliasC_pos hq); have := planeC2_pos
  positivity

theorem transferL_pos {q : ℕ} (hq : 0 < q) : 0 < transferL q := by
  unfold transferL
  have := contrC_lt_one
  exact div_pos (sourceC_pos hq) (by linarith)

theorem transferL_fix (q : ℕ) :
    contrC * transferL q + sourceC q = (1 + contrC) / 2 * transferL q := by
  unfold transferL
  rw [show (1 + contrC) / 2 - contrC = (1 - contrC) / 2 by ring]
  have : 1 - contrC ≠ 0 := by have := contrC_lt_one; linarith
  field_simp
  ring

/-- **The step of the induction.** -/
theorem levelInv_succ {s : PlaneStencil} {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q)
    (hρ1 : h / t ≤ 1) (hS2 : massC q * (h / t) ^ 2 ≤ (1 - contrC) / 2)
    (hS3 : diffC (aliasC q) * (h / t) ^ 2 ≤ 1 / 4) {n : ℕ}
    (hn : LevelInv s h t q (transferL q) n) : LevelInv s h t q (transferL q) (n + 1) := by
  have hq0 : 0 < q := by omega
  have hq1 : 1 ≤ q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  set ρ := h / t with hρ
  have hρ0 : 0 < ρ := by positivity
  have hr : 0 < ρ ^ 2 := by positivity
  set L := transferL q with hLdef
  have hL0 : 0 < L := transferL_pos hq0
  obtain ⟨hA, hT, hE, hM, hErr⟩ := hn
  set G := levelF s h t q n with hGdef
  have hG : IsGoodTransfer ρ G := isGoodTransfer_of hA hT hE hM
  set a := aliasA s h t q G with hadef
  set b := aliasB s h t G with hbdef
  set c := aliasC q with hcdef
  have hc := aliasC_pos hq0
  have hCa : ∀ Θ ∈ phaseBox, |a Θ| ≤ massC q * ρ ^ 2 := fun Θ hΘ => by
    have := aliasA_abs_le (s := s) hh ht hq0 hG.abs_le hΘ
    rw [massC]; convert this using 1; ring
  have ha0 := hCa 0 zero_mem_phaseBox
  have hcontr := contrC_lt_one
  have hc4 := quarter_le_contrC
  have hN : (1 + contrC) / 2 ≤ 1 + a 0 := by
    have := (abs_le.1 ha0).1; linarith
  have hNpos : 0 < 1 + a 0 := by linarith
  set N := 1 + a 0 with hNdef
  obtain ⟨hA', hT'⟩ := renorm_step (s := s) hh ht hq hA hT hNpos
  have hF' : ∀ Θ, levelF s h t q (n + 1) Θ = (b ((q : ℝ)⁻¹ • Θ) + a Θ) / N := fun Θ => by
    rw [levelF, computedLevel, hT' Θ, ofReal_re]
  refine ⟨hA', fun θ => by rw [hF' θ]; exact hT' θ, fun θ => ?_, fun u hu => ?_, fun Θ hΘ => ?_⟩
  · -- evenness
    have hb : ∀ θ, b (-θ) = b θ := aliasB_neg hh hG.even
    have ha : ∀ θ, a (-θ) = a θ := aliasA_neg hh hq0 hG.even hG.periodic
    rw [hF', hF', smul_neg, hb, ha]
  · -- the modulus
    set w := (q : ℝ)⁻¹ • u with hw
    have hwbox : w ∈ phaseBox := smul_mem_phaseBox hq1 hu
    set U := (u 0 ^ 2 + u 1 ^ 2) / ρ ^ 2 with hU
    have hU0 : 0 ≤ U := by positivity
    have hWU : (w 0 ^ 2 + w 1 ^ 2) / ρ ^ 2 ≤ U / 4 := by
      have e : (w 0 ^ 2 + w 1 ^ 2) / ρ ^ 2 = U / (q : ℝ) ^ 2 := by
        simp only [hw, hU, Pi.smul_apply, smul_eq_mul]; field_simp
      rw [e]
      exact div_le_div_of_nonneg_left hU0 (by norm_num) (by nlinarith)
    have h1b : 1 - b w ≤ U / 2 := by
      have hm1 := one_sub_subsTransfer_le (s := s) hh ht w
      have hmle := subsTransfer_le_one (s := s) hh ht w
      have hm0 := (subsTransfer_pos (s := s) hh ht w).le
      have hGw := hG.modulus w hwbox
      have hG1 : 0 ≤ 1 - G w := by have := (abs_le.1 (hG.abs_le w)).2; linarith
      have e : 1 - b w = (1 - subsTransfer s h t w) + subsTransfer s h t w * (1 - G w) := by
        simp only [hbdef, aliasB]; ring
      have h2 : subsTransfer s h t w * (1 - G w) ≤ 1 - G w :=
        mul_le_of_le_one_left hG1 hmle
      rw [← hρ] at hm1
      linarith
    have h2a : a 0 - a u ≤ U / 8 := by
      have h1 := (abs_le.1 (aliasA_sub_le (s := s) hh ht hρ1 hq1 hG hu)).1
      have h2 : diffC c / 2 * (u 0 ^ 2 + u 1 ^ 2) = diffC c * ρ ^ 2 / 2 * U := by
        rw [hU]; field_simp
      have h3 : diffC c * ρ ^ 2 / 2 * U ≤ 1 / 8 * U := by
        apply mul_le_mul_of_nonneg_right _ hU0; linarith
      linarith
    rw [hF' u, one_sub_div hNpos.ne', div_le_iff₀ hNpos]
    have h5 : 5 / 8 * U ≤ U * N := by nlinarith
    have e : N - (b w + a u) = (1 - b w) + (a 0 - a u) := by rw [hNdef]; ring
    rw [e]
    linarith
  · -- the error
    set w := (q : ℝ)⁻¹ • Θ with hw
    have hwbox : w ∈ phaseBox := smul_mem_phaseBox hq1 hΘ
    set W := levelWeight h t q Θ with hW
    have hW0 : 0 ≤ W := levelWeight_nonneg h t q Θ
    set c0 := (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2)⁻¹ with hc0
    set Cn := continuumTransfer h t q n w with hCn
    have hCn0 : 0 ≤ Cn := (continuumTransfer_pos h t q n w).le
    have hCn1 : Cn ≤ 1 := continuumTransfer_le_one h t q n w
    set mw := subsTransfer s h t w with hmw
    have hmw0 : 0 ≤ mw := (subsTransfer_pos hh ht w).le
    rw [hF' Θ, continuumTransfer_succ hq0.ne', ← hc0, ← hCn]
    have e : (b w + a Θ) / N - c0 * Cn =
        (mw * (G w - Cn) + (mw - c0) * Cn + (a Θ - a 0) + a 0 * (1 - c0 * Cn)) / N := by
      rw [eq_div_iff hNpos.ne', sub_mul, div_mul_cancel₀ _ hNpos.ne', hNdef]
      simp only [hbdef, aliasB, hmw]
      ring
    rw [e, abs_div, abs_of_pos hNpos, div_le_iff₀ hNpos]
    -- the four terms
    have t1 : |mw * (G w - Cn)| ≤ L * ρ ^ 2 * (contrC * W) := by
      rw [abs_mul, abs_of_nonneg hmw0]
      calc mw * |G w - Cn| ≤ mw * (L * ρ ^ 2 * levelWeight h t q w) :=
            mul_le_mul_of_nonneg_left (hErr w hwbox) hmw0
        _ = L * ρ ^ 2 * (mw * levelWeight h t q w) := by ring
        _ ≤ L * ρ ^ 2 * (contrC * W) :=
            mul_le_mul_of_nonneg_left (contraction_le hh ht hq hΘ) (by positivity)
    have t2 : |(mw - c0) * Cn| ≤ ρ ^ 2 / (12 * planeC2) * W := by
      rw [abs_mul, abs_of_nonneg hCn0]
      calc |mw - c0| * Cn ≤ |mw - c0| * 1 := mul_le_mul_of_nonneg_left hCn1 (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact source_le hh ht hq1 hΘ
    have t3 : |a Θ - a 0| ≤ (diffC c / 2 * (q : ℝ) ^ 2 + 2 * massC q) * ρ ^ 2 * W := by
      have hd := aliasA_sub_le (s := s) hh ht hρ1 hq1 hG hΘ
      have hb := (abs_sub _ _).trans (add_le_add (hCa Θ hΘ) ha0)
      set X := (Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2 with hX
      have hX0 : 0 ≤ X := by positivity
      have hΘX : Θ 0 ^ 2 + Θ 1 ^ 2 = X * ((q : ℝ) ^ 2 * ρ ^ 2) := by
        rw [hX, hρ]; field_simp
      have hDc := diffC_nonneg hc
      have hMc := (massC_pos hq0).le
      rw [hW, levelWeight, ← hX]
      rcases le_total X 1 with hle | hle
      · rw [min_eq_right hle]
        calc |a Θ - a 0| ≤ diffC c / 2 * (Θ 0 ^ 2 + Θ 1 ^ 2) := hd
          _ = diffC c / 2 * (q : ℝ) ^ 2 * ρ ^ 2 * X := by rw [hΘX]; ring
          _ ≤ _ := by
            have : 0 ≤ 2 * massC q * ρ ^ 2 * X := by positivity
            have e : (diffC c / 2 * (q : ℝ) ^ 2 + 2 * massC q) * ρ ^ 2 * X =
                diffC c / 2 * (q : ℝ) ^ 2 * ρ ^ 2 * X + 2 * massC q * ρ ^ 2 * X := by ring
            linarith
      · rw [min_eq_left hle, mul_one]
        have : 0 ≤ diffC c / 2 * (q : ℝ) ^ 2 * ρ ^ 2 := by positivity
        have e : (diffC c / 2 * (q : ℝ) ^ 2 + 2 * massC q) * ρ ^ 2 =
            diffC c / 2 * (q : ℝ) ^ 2 * ρ ^ 2 + 2 * massC q * ρ ^ 2 := by ring
        linarith
    have t4 : |a 0 * (1 - c0 * Cn)| ≤ 2 * massC q * ρ ^ 2 * W := by
      have h1 := one_sub_continuumTransfer_le hh ht hq (n + 1) Θ
      rw [continuumTransfer_succ hq0.ne', ← hc0, ← hCn] at h1
      have h0 : 0 ≤ 1 - c0 * Cn := by
        have := continuumTransfer_le_one h t q (n + 1) Θ
        rw [continuumTransfer_succ hq0.ne', ← hc0, ← hCn] at this
        linarith
      rw [abs_mul, abs_of_nonneg h0]
      calc |a 0| * (1 - c0 * Cn) ≤ massC q * ρ ^ 2 * (2 * W) :=
            mul_le_mul ha0 h1 h0 (by have := massC_pos hq0; positivity)
        _ = _ := by ring
    have hsum : |mw * (G w - Cn) + (mw - c0) * Cn + (a Θ - a 0) + a 0 * (1 - c0 * Cn)| ≤
        ρ ^ 2 * W * (contrC * L + sourceC q) := by
      have htri : |mw * (G w - Cn) + (mw - c0) * Cn + (a Θ - a 0) + a 0 * (1 - c0 * Cn)| ≤
          |mw * (G w - Cn)| + |(mw - c0) * Cn| + |a Θ - a 0| + |a 0 * (1 - c0 * Cn)| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact abs_add_le _ _
      have e2 : ρ ^ 2 * W * (contrC * L + sourceC q) = L * ρ ^ 2 * (contrC * W) +
          ρ ^ 2 / (12 * planeC2) * W + (diffC c / 2 * (q : ℝ) ^ 2 + 2 * massC q) * ρ ^ 2 * W +
            2 * massC q * ρ ^ 2 * W := by
        rw [sourceC]; field_simp; ring
      rw [e2]
      linarith
    have hfix := transferL_fix q
    rw [← hLdef] at hfix
    calc _ ≤ ρ ^ 2 * W * (contrC * L + sourceC q) := hsum
      _ = ρ ^ 2 * W * ((1 + contrC) / 2 * L) := by rw [hfix]
      _ ≤ ρ ^ 2 * W * (N * L) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hN hL0.le
      _ = L * ρ ^ 2 * W * N := by ring

/-- The threshold `ρ₀` of the first statement. -/
noncomputable def transferRho (q : ℕ) : ℝ :=
  min 1 (min ((1 - contrC) / (2 * massC q)) (1 / (4 * diffC (aliasC q) + 1)))

theorem transferRho_pos {q : ℕ} (hq : 0 < q) : 0 < transferRho q := by
  have := massC_pos hq
  have := diffC_nonneg (aliasC_pos hq)
  have := contrC_lt_one
  unfold transferRho
  refine lt_min one_pos (lt_min (div_pos (by linarith) (by positivity)) (by positivity))

/-- **The invariant holds at every level** for `ρ ≤ ρ₀`. -/
theorem levelInv_all (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ} (hq : 2 ≤ q)
    (hρ : h / t ≤ transferRho q) (n : ℕ) : LevelInv s h t q (transferL q) n := by
  have hq0 : 0 < q := by omega
  have hρ0 : 0 < h / t := by positivity
  have hρ1 : h / t ≤ 1 := hρ.trans (min_le_left _ _)
  have hsq : (h / t) ^ 2 ≤ h / t := by nlinarith
  have hMc := massC_pos hq0
  have hDc := diffC_nonneg (aliasC_pos hq0)
  have hS2 : massC q * (h / t) ^ 2 ≤ (1 - contrC) / 2 := by
    have h1 : h / t ≤ (1 - contrC) / (2 * massC q) :=
      hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have hS3 : diffC (aliasC q) * (h / t) ^ 2 ≤ 1 / 4 := by
    have h1 : h / t ≤ 1 / (4 * diffC (aliasC q) + 1) :=
      hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith
  induction n with
  | zero => exact levelInv_zero s q (transferL_pos hq0).le
  | succ n ih => exact levelInv_succ hh ht hq hρ1 hS2 hS3 ih

/-- **`prop:transfer-uniformly-close`, first sentence.** For either stencil and `q ≥ 2` there are
`C, ρ₀ > 0` with `|Â_n(Θ) - 𝒞_n(Θ)| ≤ Cρ² min(1, |Θ|²/ρ_q²)` for `ρ ≤ ρ₀`, every `n ≥ 1` and
`Θ ∈ Π`. -/
theorem transfer_uniformly_close (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ →
      ∀ n : ℕ, 1 ≤ n → ∀ Θ ∈ phaseBox,
        ‖gridFourier (computedLevel s h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ ≤
          C * (h / t) ^ 2 * min 1 ((Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2) := by
  have hq0 : 0 < q := by omega
  refine ⟨transferL q, transferRho q, transferL_pos hq0, transferRho_pos hq0,
    fun h t hh ht hρ n _ Θ hΘ => ?_⟩
  obtain ⟨-, hT, -, -, hErr⟩ := levelInv_all s hh ht hq hρ n
  rw [hT, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hErr Θ hΘ

/-! ## The sample and the sampled levels -/

/-- `∑_k ‖k‖⁻⁴` over `ℤ²`, the term at `0` being `0`. -/
noncomputable def latticeZ4 : ℝ := ∑' k : Zd 2, ‖k‖ ^ (-(4 : ℝ))

theorem latticeZ4_nonneg : 0 ≤ latticeZ4 :=
  tsum_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _

/-- **The periodization splits** on `Π` for `n ≥ 2`: `∑_k 𝒞_n(Θ + 2πk) = 𝒞_n(Θ) + R(Θ)` with
`0 ≤ R(Θ) ≤ q²ρ_q⁴π⁻⁴ ∑_{k ≠ 0}‖k‖⁻⁴`. -/
theorem periodization_split {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q n : ℕ} (hq : 1 ≤ q)
    (hn : 2 ≤ n) {Θ : Fin 2 → ℝ} (hΘ : Θ ∈ phaseBox) :
    ∃ R : ℝ, 0 ≤ R ∧ R ≤ (q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4 * latticeZ4 ∧
      ∑' k : Zd 2, continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i) =
        continuumTransfer h t q n Θ + R := by
  set B := (q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4 with hB
  have hB0 : 0 ≤ B := by positivity
  set f : Zd 2 → ℝ := fun k => continuumTransfer h t q n (fun i => Θ i + 2 * Real.pi * k i)
    with hf
  have hs : Summable f := summable_continuumTransfer_shift_box hh ht hq hn hΘ
  set g : Zd 2 → ℝ := fun k => if k = 0 then 0 else f k with hg
  have hgle : ∀ k, g k ≤ B * ‖k‖ ^ (-(4 : ℝ)) := by
    intro k
    rcases eq_or_ne k 0 with rfl | hk
    · simp only [hg, if_pos rfl, norm_zero, Real.zero_rpow (by norm_num : (-(4 : ℝ)) ≠ 0),
        mul_zero, le_refl]
    · simp only [hg, if_neg hk]
      exact continuumTransfer_shift_le hh ht hq hn hΘ hk
  have hg0 : ∀ k, 0 ≤ g k := fun k => by
    simp only [hg]; split_ifs
    · exact le_rfl
    · exact (continuumTransfer_pos _ _ _ _ _).le
  have hZ := (EisensteinSeries.summable_one_div_norm_rpow (k := 4) (by norm_num)).mul_left B
  have hgs : Summable g := hZ.of_nonneg_of_le hg0 hgle
  refine ⟨∑' k, g k, tsum_nonneg hg0, ?_, ?_⟩
  · calc ∑' k, g k ≤ ∑' k : Zd 2, B * ‖k‖ ^ (-(4 : ℝ)) := hgs.tsum_le_tsum hgle hZ
      _ = B * latticeZ4 := by rw [tsum_mul_left, latticeZ4]
  · have hf0 : f 0 = continuumTransfer h t q n Θ := by
      simp only [hf, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
    rw [hs.tsum_eq_add_tsum_ite 0, hf0]

/-- **`prop:transfer-uniformly-close`, the sample.** For `n ≥ 2`,
`sup_{Θ ∈ Π} |𝒮̂_n(Θ) - 𝒞_n(Θ)| = O(ρ⁴)` uniformly in `n`. The skeleton asked `q ≥ 2`, which
the proof does not read (a strengthening, 2026-11-15). -/
theorem transfer_uniformly_close_sample {q : ℕ} (hq1 : 1 ≤ q) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ →
      ∀ n : ℕ, 2 ≤ n → ∀ Θ ∈ phaseBox,
        ‖gridFourier (sampledLevel h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ ≤
          C * (h / t) ^ 4 := by
  have hπ := Real.pi_pos
  set C := 2 * (q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 + 1 with hC
  have hZ := latticeZ4_nonneg
  refine ⟨C, 1, by positivity, one_pos, fun h t hh ht _ n hn Θ hΘ => ?_⟩
  obtain ⟨-, -, -, hP⟩ := sampledLevel_summable_poisson hq1 hn hh ht
  obtain ⟨-, hform⟩ := hP Θ
  obtain ⟨R, hR0, hRle, hRΘ⟩ := periodization_split hh ht hq1 hn hΘ
  obtain ⟨R₀, hR₀0, hR₀le, hR₀e⟩ := periodization_split (Θ := 0) hh ht hq1 hn zero_mem_phaseBox
  have hden : ∑' k : Zd 2, continuumTransfer h t q n (fun i => 2 * Real.pi * k i) = 1 + R₀ := by
    rw [← continuumTransfer_zero h t q n, ← hR₀e]
    exact tsum_congr fun k => by congr 1; funext i; simp
  rw [hform, hRΘ, hden, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set Cn := continuumTransfer h t q n Θ
  have hCn0 : 0 ≤ Cn := (continuumTransfer_pos _ _ _ _ _).le
  have hCn1 : Cn ≤ 1 := continuumTransfer_le_one _ _ _ _ _
  have e : (Cn + R) / (1 + R₀) - Cn = (R - R₀ * Cn) / (1 + R₀) := by
    field_simp; ring
  have hB : (q : ℝ) ^ 2 * (q * h / t) ^ 4 / Real.pi ^ 4 * latticeZ4 =
      (q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 * (h / t) ^ 4 := by ring
  have hpos : 0 < 1 + R₀ := by linarith
  rw [e, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  have h1 : |R - R₀ * Cn| ≤ R + R₀ := by
    rw [abs_le]; constructor <;> nlinarith
  have h4 : 0 ≤ (h / t) ^ 4 := by positivity
  have h5 : 0 ≤ (q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 * (h / t) ^ 4 := by positivity
  rw [hB] at hRle hR₀le
  calc |R - R₀ * Cn| ≤ R + R₀ := h1
    _ ≤ 2 * ((q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 * (h / t) ^ 4) := by linarith
    _ ≤ C * (h / t) ^ 4 := by
        have e : (2 * (q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 + 1) * (h / t) ^ 4 =
            2 * ((q : ℝ) ^ 6 / Real.pi ^ 4 * latticeZ4 * (h / t) ^ 4) + (h / t) ^ 4 := by ring
        rw [hC, e]; linarith
    _ ≤ C * (h / t) ^ 4 * (1 + R₀) := le_mul_of_one_le_right (by positivity) (by linarith)

/-- **`prop:transfer-uniformly-close`, the sampled levels.** For either stencil and `q ≥ 2`,
`sup_{Θ ∈ Π} |Â_n(Θ) - 𝒮̂_n(Θ)| ≤ C'ρ²` uniformly in `n ≥ 2`, for `ρ ≤ ρ₀`. -/
theorem transfer_uniformly_close_sampled_levels (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C' ρ₀ : ℝ, 0 < C' ∧ 0 < ρ₀ ∧ ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ →
      ∀ n : ℕ, 2 ≤ n → ∀ Θ ∈ phaseBox,
        ‖gridFourier (computedLevel s h t q n) Θ - gridFourier (sampledLevel h t q n) Θ‖ ≤
          C' * (h / t) ^ 2 := by
  obtain ⟨C₁, ρ₁, hC₁, hρ₁, h1⟩ := transfer_uniformly_close s hq
  obtain ⟨C₂, ρ₂, hC₂, hρ₂, h2⟩ := transfer_uniformly_close_sample (by omega : 1 ≤ q)
  refine ⟨C₁ + C₂, min 1 (min ρ₁ ρ₂), by positivity, lt_min one_pos (lt_min hρ₁ hρ₂),
    fun h t hh ht hρ n hn Θ hΘ => ?_⟩
  have hρ0 : 0 < h / t := by positivity
  have hρ1 : h / t ≤ 1 := hρ.trans (min_le_left _ _)
  have hρa : h / t ≤ ρ₁ := hρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρb : h / t ≤ ρ₂ := hρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have e1 := h1 h t hh ht hρa n (by omega) Θ hΘ
  have e2 := h2 h t hh ht hρb n hn Θ hΘ
  have hmin : min 1 ((Θ 0 ^ 2 + Θ 1 ^ 2) / (q * h / t) ^ 2) ≤ 1 := min_le_left _ _
  have h4 : (h / t) ^ 4 ≤ (h / t) ^ 2 := by
    rw [show (h / t) ^ 4 = (h / t) ^ 2 * (h / t) ^ 2 by ring]
    exact mul_le_of_le_one_right (by positivity) (by nlinarith)
  calc ‖gridFourier (computedLevel s h t q n) Θ - gridFourier (sampledLevel h t q n) Θ‖
      ≤ ‖gridFourier (computedLevel s h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ +
          ‖gridFourier (sampledLevel h t q n) Θ - (continuumTransfer h t q n Θ : ℂ)‖ := by
        rw [norm_sub_rev (gridFourier (sampledLevel h t q n) Θ)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C₁ * (h / t) ^ 2 * 1 + C₂ * (h / t) ^ 2 := by
        gcongr
        · exact e1.trans (by gcongr)
        · exact e2.trans (by gcongr)
    _ = (C₁ + C₂) * (h / t) ^ 2 := by ring

end Pyramids
