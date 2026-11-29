/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.FullMehrstellen
import Pyramids.Line.ZConv
import Pyramids.Helmholtz.MehrstellenSplitting

/-!
# `prop:positivity-threshold`: the threshold of positivity of the full Mehrstellen kernel

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:positivity-threshold`, chapter 5. Wave 2c:
`positivity_threshold` moved here from `PyramidsSkeleton.Ch05Helmholtz`, its statement unchanged.

## The route

* **Sufficiency** is the printed one: for `ν ≥ 1/8` the Neumann series of
  `lem:mehrstellen-splitting` is nonnegative, `B` is nonnegative, and the mass is `1`
  (`full_mehrstellen_1`).
* **Necessity, one variable.** At the phase `(x, y)`, with `ξ = cos y`, the transform is
  `(b₀ + cos x/6)/(A + Q cos x)` (`gridFourier_mehrstellenKernelNu`). With `Σ = √(A² - Q²)` and
  `z = -Q/(A + Σ)`, `A + Q cos x = ((A + Σ)/2)(1 - 2z cos x + z²)` holds also where `Q = 0`
  (`lz_factor`), and the Poisson kernel (`hasSum_poisson`) gives the series in `x` with the
  coefficients `lcoef`; at `n ≥ 1` the coefficient is `H zⁿ⁻¹`, `H = K(b₀z + (1 + z²)/12)`,
  `K = 2/((A + Σ)(1 - z²))`, which is continuous in `ξ` with no division by `Q`.
* **The axis coefficient as a line integral** (`integral_coeff_line`): the rows `m ↦ κ(n, m)` give,
  for each `y`, a series in `x` with the coefficients `∑ₘ κ(n, m)e^{imy}`; the coefficient
  formula (`integral_coeff_of_hasSum`) identifies them with `lcoef`, and once more in `y` gives
  `2π κ(n, 0) = ∫_{-π}^{π} H(cos y) z(cos y)ⁿ⁻¹ dy`.
* **The largest `|z|`** is at `ξ = -1` alone (`abs_zf_lt`): `|z| = |Q|/(A + Σ)` increases with
  `|Q|/A` (`abs_lz_lt_abs_lz`), and `|Q(ξ)| A(-1) < Q(-1) A(ξ)` for `ξ ∈ (-1, 1]` is two linear
  inequalities in `ξ`. There `z < 0` and `H > 0`, the latter from `A > 3Q` (`Hf_neg_one_pos`).
* **Laplace's method, crude** (`eventually_integral_neg`): near `y = π` the integrand is at most
  `-(H(-1)/2)aⁿ⁻¹`, elsewhere at most `M bⁿ⁻¹` with `b < a`, so the integral is negative for every
  large even `n`. The asymptotic `G(π)z(π)ⁿ(2πnψ)^{-1/2}` of the printed proof is not needed for
  the sign and is not proved.
-/

namespace Pyramids

open MeasureTheory Set Filter Complex
open scoped Topology Real

/-! ## Fourier series on `[-π, π]` -/



/-- **The Poisson kernel**: `∑_{n ∈ ℤ} z^{|n|} e^{inx} = (1 - z²)/(1 - 2z cos x + z²)` for
`|z| < 1`. -/
theorem hasSum_poisson {z : ℝ} (hz : |z| < 1) (x : ℝ) :
    HasSum (fun n : ℤ => ((z ^ n.natAbs : ℝ) : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * I))
      (((1 - z ^ 2) / (1 - 2 * z * Real.cos x + z ^ 2) : ℝ) : ℂ) := by
  set w : ℂ := (z : ℂ) * Complex.exp ((x : ℂ) * I) with hw
  set v : ℂ := (z : ℂ) * Complex.exp (-((x : ℂ) * I)) with hv
  have hwn : ‖w‖ < 1 := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact hz
  have hvn : ‖v‖ < 1 := by
    have : ‖Complex.exp (-((x : ℂ) * I))‖ = 1 := by
      rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hv, norm_mul, Complex.norm_real, Real.norm_eq_abs, this, mul_one]
    exact hz
  have h1 : HasSum (fun m : ℕ => w ^ m) (1 - w)⁻¹ := hasSum_geometric_of_norm_lt_one hwn
  have h2 : HasSum (fun m : ℕ => v * v ^ m) (v * (1 - v)⁻¹) :=
    (hasSum_geometric_of_norm_lt_one hvn).mul_left v
  have hsum := HasSum.of_nat_of_neg_add_one (f := fun n : ℤ =>
    ((z ^ n.natAbs : ℝ) : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * I))
    (h1.congr_fun fun m => by
      simp only [Int.natAbs_natCast, Int.cast_natCast, hw]
      rw [mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf)
    (h2.congr_fun fun m => by
      have e : (-((m : ℤ) + 1)).natAbs = m + 1 := by omega
      simp only [e, hv]
      rw [← pow_succ', mul_pow, ← Complex.exp_nat_mul]
      push_cast
      ring_nf)
  convert hsum using 1
  have hcos : Complex.cos (x : ℂ) =
      (Complex.exp ((x : ℂ) * I) + Complex.exp (-((x : ℂ) * I))) / 2 := by
    rw [Complex.cos]
    ring_nf
  have he : Complex.exp ((x : ℂ) * I) * Complex.exp (-((x : ℂ) * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hwv : w * v = (z : ℂ) ^ 2 := by
    rw [hw, hv, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one,
      sq]
  have hden : (1 - w) * (1 - v) = ((1 - 2 * z * Real.cos x + z ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [hcos, hw, hv]
    linear_combination (z : ℂ) ^ 2 * he
  have hw1 : (1 - w) ≠ 0 := by
    intro h
    have : w = 1 := by linear_combination -h
    rw [this, norm_one] at hwn
    exact lt_irrefl _ hwn
  have hv1 : (1 - v) ≠ 0 := by
    intro h
    have : v = 1 := by linear_combination -h
    rw [this, norm_one] at hvn
    exact lt_irrefl _ hvn
  have hden0 : ((1 - 2 * z * Real.cos x + z ^ 2 : ℝ) : ℂ) ≠ 0 := by
    rw [← hden]
    exact mul_ne_zero hw1 hv1
  rw [Complex.ofReal_div, div_eq_iff hden0, ← hden]
  field_simp
  push_cast
  linear_combination (z : ℂ) ^ 2 * he

/-! ## The coefficients of `(b + cos x/6)/(A + Q cos x)` -/

/-- `Σ := √(A² - Q²)`. -/
noncomputable def lsig (A Q : ℝ) : ℝ := Real.sqrt (A ^ 2 - Q ^ 2)

/-- `z := -Q/(A + Σ)`, the root of `Qz² + 2Az + Q = 0` in `(-1, 1)`. -/
noncomputable def lz (A Q : ℝ) : ℝ := -Q / (A + lsig A Q)

/-- `K := 2/((A + Σ)(1 - z²))`. -/
noncomputable def lK (A Q : ℝ) : ℝ := 2 / ((A + lsig A Q) * (1 - lz A Q ^ 2))

/-- **The `n`-th coefficient** of `(b + cos x/6)/(A + Q cos x)`:
`K(b z^{|n|} + (z^{|n-1|} + z^{|n+1|})/12)`. -/
noncomputable def lcoef (A Q b : ℝ) (n : ℤ) : ℝ :=
  lK A Q * (b * lz A Q ^ n.natAbs + (lz A Q ^ (n - 1).natAbs + lz A Q ^ (n + 1).natAbs) / 12)

section Coef

variable {A Q : ℝ}

theorem lsig_pos (h : |Q| < A) : 0 < lsig A Q := by
  have h0 : 0 ≤ |Q| := abs_nonneg Q
  have : Q ^ 2 < A ^ 2 := by
    rw [← sq_abs Q]
    nlinarith
  exact Real.sqrt_pos.2 (by linarith)

theorem lsig_sq (h : |Q| < A) : lsig A Q ^ 2 = A ^ 2 - Q ^ 2 := by
  have h0 : 0 ≤ |Q| := abs_nonneg Q
  have : Q ^ 2 < A ^ 2 := by
    rw [← sq_abs Q]
    nlinarith
  exact Real.sq_sqrt (by linarith)

theorem lz_mul (h : |Q| < A) : lz A Q * (A + lsig A Q) = -Q := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  rw [lz, div_mul_cancel₀ _ hp.ne']

theorem abs_lz_lt_one (h : |Q| < A) : |lz A Q| < 1 := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  rw [lz, abs_div, abs_neg, abs_of_pos hp, div_lt_one hp]
  linarith [lsig_pos h]

/-- **`A + Qc = ((A + Σ)/2)(1 - 2zc + z²)`.** -/
theorem lz_factor (h : |Q| < A) (c : ℝ) :
    A + Q * c = (A + lsig A Q) / 2 * (1 - 2 * lz A Q * c + lz A Q ^ 2) := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  have hs := lsig_sq h
  rw [lz]
  field_simp
  nlinarith [hs]

theorem summable_lcoef (h : |Q| < A) (b : ℝ) : Summable fun n => ‖(lcoef A Q b n : ℂ)‖ := by
  have hz := abs_lz_lt_one h
  have h0 := summable_pow_natAbs hz
  have h1 : Summable fun n : ℤ => |lz A Q| ^ (n - 1).natAbs :=
    (Equiv.addRight (1 : ℤ)).summable_iff.1 (h0.congr fun n => by simp)
  have h2 : Summable fun n : ℤ => |lz A Q| ^ (n + 1).natAbs :=
    (Equiv.subRight (1 : ℤ)).summable_iff.1 (h0.congr fun n => by simp)
  have hS : Summable fun n : ℤ => |lK A Q| * (|b| * |lz A Q| ^ n.natAbs +
      (|lz A Q| ^ (n - 1).natAbs + |lz A Q| ^ (n + 1).natAbs) / 12) :=
    ((h0.mul_left |b|).add ((h1.add h2).div_const 12)).mul_left _
  refine hS.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, lcoef, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by rw [abs_mul, abs_pow])) ?_)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (le_of_eq ?_)) (by norm_num)
  rw [abs_pow, abs_pow]

/-- **The Fourier series of `(b + cos x/6)/(A + Q cos x)`.** -/
theorem hasSum_lcoef (h : |Q| < A) (b x : ℝ) :
    HasSum (fun n : ℤ => (lcoef A Q b n : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * I))
      (((b + Real.cos x / 6) / (A + Q * Real.cos x) : ℝ) : ℂ) := by
  have hz := abs_lz_lt_one h
  set z := lz A Q with hzdef
  set S : ℝ := (1 - z ^ 2) / (1 - 2 * z * Real.cos x + z ^ 2) with hSdef
  have P := hasSum_poisson hz x
  rw [← hSdef] at P
  set e : ℂ := Complex.exp ((x : ℂ) * I) with he
  set e' : ℂ := Complex.exp (-((x : ℂ) * I)) with he'
  have hs1 : HasSum (fun n : ℤ => ((z ^ (n - 1).natAbs : ℝ) : ℂ) *
      Complex.exp (((n * x : ℝ) : ℂ) * I)) (e * S) := by
    refine (Equiv.addRight (1 : ℤ)).hasSum_iff.1 ((P.mul_left e).congr_fun fun m => ?_)
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right, he]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hs2 : HasSum (fun n : ℤ => ((z ^ (n + 1).natAbs : ℝ) : ℂ) *
      Complex.exp (((n * x : ℝ) : ℂ) * I)) (e' * S) := by
    refine (Equiv.subRight (1 : ℤ)).hasSum_iff.1 ((P.mul_left e').congr_fun fun m => ?_)
    simp only [Function.comp_apply, Equiv.subRight_apply, sub_add_cancel, he']
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have H := (((P.mul_left (b : ℂ)).add ((hs1.add hs2).div_const 12)).mul_left (lK A Q : ℂ))
  have hval : (((b + Real.cos x / 6) / (A + Q * Real.cos x) : ℝ) : ℂ) =
      (lK A Q : ℂ) * ((b : ℂ) * (S : ℂ) + (e * S + e' * S) / 12) := by
    have hcos : e + e' = ((2 * Real.cos x : ℝ) : ℂ) := by
      rw [he, he']
      push_cast
      rw [Complex.cos]
      ring_nf
    have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
    have hc := Real.abs_cos_le_one x
    have hAQ : 0 < A + Q * Real.cos x := by
      have : |Q * Real.cos x| ≤ |Q| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) hc
      linarith [neg_abs_le (Q * Real.cos x)]
    have hfac := lz_factor h (Real.cos x)
    have hden : 0 < 1 - 2 * z * Real.cos x + z ^ 2 := by
      have : 0 < (A + lsig A Q) / 2 * (1 - 2 * z * Real.cos x + z ^ 2) := by
        rw [← hfac]
        exact hAQ
      exact pos_of_mul_pos_right this (by positivity)
    have hz2 : 0 < 1 - z ^ 2 := by
      have := abs_lt.1 hz
      nlinarith
    have hreal : (b + Real.cos x / 6) / (A + Q * Real.cos x) =
        lK A Q * (b * S + (2 * Real.cos x * S) / 12) := by
      rw [lK, hSdef, hfac, ← hzdef]
      field_simp
      ring
    rw [hreal, ← add_mul, hcos]
    push_cast
    ring
  rw [hval]
  refine H.congr_fun fun n => ?_
  simp only [lcoef]
  push_cast
  ring

/-- For `n ≥ 1`, the coefficient is `K z^{n-1}(bz + (1 + z²)/12)`. -/
theorem lcoef_succ (b : ℝ) (n : ℕ) :
    lcoef A Q b ((n : ℤ) + 1) =
      lK A Q * lz A Q ^ n * (b * lz A Q + (1 + lz A Q ^ 2) / 12) := by
  have e1 : ((n : ℤ) + 1).natAbs = n + 1 := by omega
  have e2 : ((n : ℤ) + 1 - 1).natAbs = n := by omega
  have e3 : ((n : ℤ) + 1 + 1).natAbs = n + 2 := by omega
  rw [lcoef, e1, e2, e3]
  ring

end Coef

/-! ## From the plane to a line integral -/

theorem vec2_eta (p : Zd 2) : ![p 0, p 1] = p := by
  funext i
  fin_cases i <;> rfl

/-- **A coefficient on the axis as a line integral.** If, for every `y`, the transform of a summable
kernel `κ` on `ℤ²` at `(x, y)` is the absolutely convergent series `∑ₙ aₙ(y) e^{inx}`, then
`∫_{-π}^{π} aₙ(y) dy = 2π κ(n, 0)`. -/
theorem integral_coeff_line {κ : Zd 2 → ℝ} (hκ : Summable κ) {a : ℤ → ℝ → ℝ}
    (ha : ∀ y, Summable fun n => ‖(a n y : ℂ)‖)
    (haF : ∀ x y : ℝ, HasSum (fun n : ℤ => (a n y : ℂ) * Complex.exp (((n * x : ℝ) : ℂ) * I))
      (gridFourier κ ![x, y])) (n : ℤ) :
    ∫ y in Icc (-π) π, (a n y : ℂ) = ((2 * π : ℝ) : ℂ) * (κ ![n, 0] : ℂ) := by
  have hrow : ∀ n : ℤ, Summable fun m : ℤ => κ ![n, m] := fun n =>
    hκ.comp_injective fun m m' h => by simpa using congrFun h 1
  set c : ℤ → ℝ → ℂ := fun n y =>
    ∑' m : ℤ, (κ ![n, m] : ℂ) * Complex.exp (((m * y : ℝ) : ℂ) * I) with hc
  have hrowN : ∀ n, Summable fun m : ℤ => ‖(κ ![n, m] : ℂ)‖ := fun n => by
    simpa [Complex.norm_real] using (hrow n).abs
  have hrowC : ∀ n y, HasSum (fun m : ℤ => (κ ![n, m] : ℂ) *
      Complex.exp (((m * y : ℝ) : ℂ) * I)) (c n y) := by
    intro n y
    refine Summable.hasSum ?_
    refine Summable.of_norm_bounded (hrowN n) fun m => le_of_eq ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  set e := piFinTwoEquiv (fun _ : Fin 2 => ℤ) with he
  have hcol : ∀ x y, HasSum (fun n : ℤ => c n y * Complex.exp (((n * x : ℝ) : ℂ) * I))
      (gridFourier κ ![x, y]) := by
    intro x y
    set f : ℤ × ℤ → ℂ := fun p => (κ ![p.1, p.2] : ℂ) *
      Complex.exp ((((p.1 : ℝ) * x + (p.2 : ℝ) * y : ℝ) : ℂ) * I) with hf
    have hg : HasSum (fun p : Zd 2 => (κ p : ℂ) *
        Complex.exp (((∑ i, (p i : ℝ) * (![x, y] : Fin 2 → ℝ) i : ℝ) : ℂ) * I))
        (gridFourier κ ![x, y]) := by
      rw [gridFourier]
      refine Summable.hasSum ?_
      refine Summable.of_norm_bounded hκ.abs fun p => le_of_eq ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hf' : HasSum f (gridFourier κ ![x, y]) := by
      refine e.hasSum_iff.1 (hg.congr_fun fun p => ?_)
      simp only [Function.comp_apply, hf, he, piFinTwoEquiv_apply, vec2_eta, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    refine hf'.prod_fiberwise fun n => ?_
    refine ((hrowC n y).mul_right (Complex.exp (((n * x : ℝ) : ℂ) * I))).congr_fun fun m => ?_
    simp only [hf]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hcN : ∀ y, Summable fun n => ‖c n y‖ := by
    intro y
    have h2 : Summable fun p : ℤ × ℤ => |κ ![p.1, p.2]| :=
      e.summable_iff.1 (hκ.abs.congr fun p => by
        simp only [Function.comp_apply, he, piFinTwoEquiv_apply, vec2_eta])
    refine h2.prod.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
    · refine (hrowN n).congr fun m => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    · refine tsum_congr fun m => ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hpi : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
  have hca : ∀ n y, c n y = a n y := by
    intro n y
    have h1 := integral_coeff_of_hasSum (hcN y) (fun x => hcol x y) n
    have h2 := integral_coeff_of_hasSum (ha y) (fun x => haF x y) n
    exact mul_left_cancel₀ hpi (h1.symm.trans h2)
  have h3 := integral_coeff_of_hasSum (hrowN n) (hrowC n) 0
  simp only [Int.cast_zero, zero_mul, Complex.ofReal_zero, neg_zero, Complex.exp_zero,
    mul_one, hca] at h3
  exact h3

/-! ## The transform of `κ^M` at `ν` -/

/-- `A(ξ) := α₀ + α₁ξ`, with `α₀ = 2/3 + (10/3)ν`, `α₁ = 1/6 - (4/3)ν`. -/
noncomputable def mA (ν ξ : ℝ) : ℝ := (2 / 3 + 10 / 3 * ν) + (1 / 6 - 4 / 3 * ν) * ξ

/-- `Q(ξ) := α₁ - (2/3)νξ`. -/
noncomputable def mQ (ν ξ : ℝ) : ℝ := (1 / 6 - 4 / 3 * ν) - 2 / 3 * ν * ξ

/-- `b₀(ξ) := 2/3 + ξ/6`. -/
noncomputable def mb (ξ : ℝ) : ℝ := 2 / 3 + ξ / 6

theorem abs_mQ_lt_mA {ν ξ : ℝ} (hν : 0 < ν) (hξ : ξ ∈ Icc (-1 : ℝ) 1) : |mQ ν ξ| < mA ν ξ := by
  obtain ⟨h1, h2⟩ := hξ
  rw [abs_lt, mA, mQ]
  constructor <;> nlinarith [mul_nonneg hν.le (by linarith : (0 : ℝ) ≤ 1 + ξ),
    mul_nonneg hν.le (by linarith : (0 : ℝ) ≤ 1 - ξ)]

theorem one_add_mul_div_inv (ν Φ B : ℝ) (hB : B ≠ 0) :
    (1 + ν * (Φ / B))⁻¹ = B / (B + ν * Φ) := by
  rw [show 1 + ν * (Φ / B) = (B + ν * Φ) / B by field_simp, inv_div]

/-- **The transform of `κ^M` at `ν_h = ν`**: at the phase `(x, y)`, with `ξ = cos y`, it is
`(b₀ + cos x/6)/(A + Q cos x)`. -/
theorem gridFourier_mehrstellenKernelNu {ν : ℝ} (hν : 0 < ν) (x y : ℝ) :
    gridFourier (mehrstellenKernelNu ν) ![x, y] =
      (((mb (Real.cos y) + Real.cos x / 6) /
        (mA ν (Real.cos y) + mQ ν (Real.cos y) * Real.cos x) : ℝ) : ℂ) := by
  have ht : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hT := (full_mehrstellen_1 one_pos ht).2.2.2.2.2.2.2.2.2.2 ![x, y]
  have hk : mehrstellenKernel 1 (Real.sqrt ν) = mehrstellenKernelNu ν := by
    rw [mehrstellenKernel, Real.sq_sqrt hν.le, one_pow, div_one]
  rw [hk, one_smul] at hT
  rw [hT]
  congr 1
  have hc1 := Real.neg_one_le_cos x
  have hc2 := Real.cos_le_one x
  have hc3 := Real.neg_one_le_cos y
  have hc4 := Real.cos_le_one y
  have hB : 0 < 2 / 3 + (Real.cos x + Real.cos y) / 6 := by linarith
  have hden : 0 < mA ν (Real.cos y) + mQ ν (Real.cos y) * Real.cos x := by
    have h := abs_mQ_lt_mA hν ⟨hc3, hc4⟩
    have : |mQ ν (Real.cos y) * Real.cos x| ≤ |mQ ν (Real.cos y)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one x)
    linarith [neg_abs_le (mQ ν (Real.cos y) * Real.cos x)]
  have e5 : 1 - 1 ^ 2 / 12 * fivePointSymbol 1 ![x, y] =
      2 / 3 + (Real.cos x + Real.cos y) / 6 := by
    simp only [fivePointSymbol, gridSymbol, one_smul, one_pow, inv_one, one_mul,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [mehrstellenSymbol, e5]
  simp only [ninePointSymbol, one_pow, inv_one, one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Real.sq_sqrt hν.le]
  have hinv : ∀ Φ : ℝ, (1 + ν * (Φ / (2 / 3 + (Real.cos x + Real.cos y) / 6)))⁻¹ =
      (2 / 3 + (Real.cos x + Real.cos y) / 6) /
        (2 / 3 + (Real.cos x + Real.cos y) / 6 + ν * Φ) := fun Φ =>
    one_add_mul_div_inv ν Φ _ hB.ne'
  rw [hinv]
  congr 1
  · simp only [mb]
    ring
  · simp only [mA, mQ]
    ring

/-! ## The coefficients as functions of `ξ = cos y` -/

section Xi

theorem abs_lz_eq {A Q : ℝ} (h : |Q| < A) : |lz A Q| = |Q| / (A + lsig A Q) := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  rw [lz, abs_div, abs_neg, abs_of_pos hp]

/-- **`|z|` increases with `|Q|/A`.** -/
theorem abs_lz_lt_abs_lz {A Q A' Q' : ℝ} (h : |Q| < A) (h' : |Q'| < A')
    (hc : |Q| * A' < |Q'| * A) : |lz A Q| < |lz A' Q'| := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  have hp' : 0 < A' + lsig A' Q' := by linarith [lsig_pos h', abs_nonneg Q']
  rw [abs_lz_eq h, abs_lz_eq h', div_lt_div_iff₀ hp hp']
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg Q) h
  have hA' : 0 < A' := lt_of_le_of_lt (abs_nonneg Q') h'
  have hs := lsig_pos h
  have hs' := lsig_pos h'
  have hq2 : Q ^ 2 * A' ^ 2 < Q' ^ 2 * A ^ 2 := by
    have := mul_self_lt_mul_self (mul_nonneg (abs_nonneg Q) hA'.le) hc
    nlinarith [sq_abs Q, sq_abs Q']
  have hsq : (|Q| * lsig A' Q') ^ 2 ≤ (|Q'| * lsig A Q) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, lsig_sq h, lsig_sq h']
    nlinarith
  have hle : |Q| * lsig A' Q' ≤ |Q'| * lsig A Q :=
    le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (abs_nonneg _) hs.le) hsq
  nlinarith

/-- `Qz² + 2Az + Q = 0`. -/
theorem lz_root {A Q : ℝ} (h : |Q| < A) : Q * lz A Q ^ 2 + 2 * A * lz A Q + Q = 0 := by
  have hp : 0 < A + lsig A Q := by linarith [lsig_pos h, abs_nonneg Q]
  have hs := lsig_sq h
  rw [lz]
  field_simp
  linear_combination Q * hs

/-- `z(ξ)`. -/
noncomputable def zf (ν ξ : ℝ) : ℝ := lz (mA ν ξ) (mQ ν ξ)

/-- `H(ξ) := K(b₀z + (1 + z²)/12)`, so that the coefficient at `n + 1` is `H zⁿ`. -/
noncomputable def Hf (ν ξ : ℝ) : ℝ :=
  lK (mA ν ξ) (mQ ν ξ) * (mb ξ * zf ν ξ + (1 + zf ν ξ ^ 2) / 12)

theorem lcoef_succ_eq (ν ξ : ℝ) (n : ℕ) :
    lcoef (mA ν ξ) (mQ ν ξ) (mb ξ) ((n : ℤ) + 1) = Hf ν ξ * zf ν ξ ^ n := by
  rw [lcoef_succ, Hf, zf]
  ring

variable {ν : ℝ}

theorem continuousOn_zf (hν : 0 < ν) : ContinuousOn (zf ν) (Icc (-1) 1) := by
  have hc : Continuous fun ξ => mA ν ξ + lsig (mA ν ξ) (mQ ν ξ) := by
    unfold mA mQ lsig
    fun_prop
  have hq : Continuous fun ξ => -mQ ν ξ := by
    unfold mQ
    fun_prop
  refine hq.continuousOn.div hc.continuousOn fun ξ hξ => ?_
  have h := abs_mQ_lt_mA hν hξ
  linarith [lsig_pos h, abs_nonneg (mQ ν ξ)]

theorem continuousOn_Hf (hν : 0 < ν) : ContinuousOn (Hf ν) (Icc (-1) 1) := by
  have hz := continuousOn_zf hν
  have hc : Continuous fun ξ => mA ν ξ + lsig (mA ν ξ) (mQ ν ξ) := by
    unfold mA mQ lsig
    fun_prop
  have hb : Continuous fun ξ => mb ξ := by
    unfold mb
    fun_prop
  have hK : ContinuousOn (fun ξ => lK (mA ν ξ) (mQ ν ξ)) (Icc (-1) 1) := by
    refine continuousOn_const.div (hc.continuousOn.mul (continuousOn_const.sub (hz.pow 2)))
      fun ξ hξ => ?_
    have h := abs_mQ_lt_mA hν hξ
    have hp : 0 < mA ν ξ + lsig (mA ν ξ) (mQ ν ξ) := by
      linarith [lsig_pos h, abs_nonneg (mQ ν ξ)]
    have h1 : 0 < 1 - zf ν ξ ^ 2 := by
      have := abs_lt.1 (abs_lz_lt_one h)
      simp only [zf]
      nlinarith
    exact (mul_pos hp h1).ne'
  exact hK.mul ((hb.continuousOn.mul hz).add ((continuousOn_const.add (hz.pow 2)).div_const _))

/-- **The largest `|z|` is at `ξ = -1` alone**, for `0 < ν < 1/8`. -/
theorem abs_zf_lt (hν : 0 < ν) (hν8 : ν < 1 / 8) {ξ : ℝ} (hξ : ξ ∈ Ioc (-1 : ℝ) 1) :
    |zf ν ξ| < |zf ν (-1)| := by
  have hξ' : ξ ∈ Icc (-1 : ℝ) 1 := ⟨hξ.1.le, hξ.2⟩
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  refine abs_lz_lt_abs_lz (abs_mQ_lt_mA hν hξ') (abs_mQ_lt_mA hν hm1) ?_
  have hq0 : 0 < mQ ν (-1) := by
    simp only [mQ]
    linarith
  rw [abs_of_pos hq0]
  obtain ⟨h1, h2⟩ := hξ
  have hα1 : 0 < 1 / 6 - 4 / 3 * ν := by linarith
  have k1 : 0 < (1 + ξ) * ((1 / 6 - 4 / 3 * ν) ^ 2 + 2 / 3 * ν * (2 / 3 + 10 / 3 * ν)) := by
    apply mul_pos (by linarith)
    positivity
  have k2 : 0 < (1 + ξ) * ((1 / 6 - 4 / 3 * ν) * ((2 / 3 + 10 / 3 * ν) + 2 / 3 * ν)) := by
    apply mul_pos (by linarith)
    positivity
  have k3 : 0 ≤ (1 - ξ) * (((1 / 6 - 4 / 3 * ν) + 2 / 3 * ν) *
      ((2 / 3 + 10 / 3 * ν) - (1 / 6 - 4 / 3 * ν))) := by
    apply mul_nonneg (by linarith)
    apply mul_nonneg <;> linarith
  rcases le_or_gt 0 (mQ ν ξ) with hq | hq
  · rw [abs_of_nonneg hq]
    simp only [mA, mQ] at *
    nlinarith
  · rw [abs_of_neg hq]
    simp only [mA, mQ] at *
    nlinarith

theorem zf_neg_one_neg (hν : 0 < ν) (hν8 : ν < 1 / 8) : zf ν (-1) < 0 := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h := abs_mQ_lt_mA hν hm1
  have hp : 0 < mA ν (-1) + lsig (mA ν (-1)) (mQ ν (-1)) := by
    linarith [lsig_pos h, abs_nonneg (mQ ν (-1))]
  have hq0 : 0 < mQ ν (-1) := by
    simp only [mQ]
    linarith
  rw [zf, lz]
  exact div_neg_of_neg_of_pos (by linarith) hp

theorem Hf_neg_one_pos (hν : 0 < ν) (hν8 : ν < 1 / 8) : 0 < Hf ν (-1) := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h := abs_mQ_lt_mA hν hm1
  have hp : 0 < mA ν (-1) + lsig (mA ν (-1)) (mQ ν (-1)) := by
    linarith [lsig_pos h, abs_nonneg (mQ ν (-1))]
  have hz1 : 0 < 1 - zf ν (-1) ^ 2 := by
    have := abs_lt.1 (abs_lz_lt_one h)
    simp only [zf]
    nlinarith
  have hK : 0 < lK (mA ν (-1)) (mQ ν (-1)) := by
    rw [lK]
    exact div_pos two_pos (mul_pos hp hz1)
  have hz := zf_neg_one_neg hν hν8
  have hroot := lz_root h
  have hq0 : 0 < mQ ν (-1) := by
    simp only [mQ]
    linarith
  have h3 : mA ν (-1) - 3 * mQ ν (-1) = 20 / 3 * ν := by
    simp only [mA, mQ]
    ring
  rw [Hf]
  refine mul_pos hK ?_
  have hb : mb (-1) = 1 / 2 := by
    simp only [mb]
    norm_num
  rw [hb]
  simp only [zf] at hz ⊢
  have key : 12 * mQ ν (-1) * (1 / 2 * lz (mA ν (-1)) (mQ ν (-1)) +
      (1 + lz (mA ν (-1)) (mQ ν (-1)) ^ 2) / 12) =
      2 * lz (mA ν (-1)) (mQ ν (-1)) * (3 * mQ ν (-1) - mA ν (-1)) := by
    linear_combination hroot
  have : 0 < 2 * lz (mA ν (-1)) (mQ ν (-1)) * (3 * mQ ν (-1) - mA ν (-1)) := by
    apply mul_pos_of_neg_of_neg (by linarith)
    linarith
  rw [← key] at this
  exact pos_of_mul_pos_right this (by linarith)

end Xi

/-! ## Laplace's method, in the crude form the sign needs -/

/-- `cos y ≤ -1 + (π - y)²/2`. -/
theorem cos_le_neg_one_add (y : ℝ) : Real.cos y ≤ -1 + (π - y) ^ 2 / 2 := by
  have h := Real.one_sub_sq_div_two_le_cos (x := π - y)
  rw [Real.cos_pi_sub] at h
  linarith

/-- **The sign of `∫ H(cos y) z(cos y)^{2k+1} dy` for large `k`.** If `z` and `H` are continuous on
`[-1, 1]`, `z(-1) < 0 < H(-1)`, and `|z|` is largest at `-1` alone, the integral over `[-π, π]` is
negative for every large `k`: the part near `y = π` is at most `-cH(-1)a^{2k+1}`, the rest at most
`C b^{2k+1}` with `b < a`. -/
theorem eventually_integral_neg {z H : ℝ → ℝ} (hz : ContinuousOn z (Icc (-1) 1))
    (hH : ContinuousOn H (Icc (-1) 1)) (hz0 : z (-1) < 0) (hH0 : 0 < H (-1))
    (hmax : ∀ ξ ∈ Ioc (-1 : ℝ) 1, |z ξ| < |z (-1)|) :
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k →
      ∫ y in (-π)..π, H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) < 0 := by
  have hm1 : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have hcosI : ∀ y : ℝ, Real.cos y ∈ Icc (-1 : ℝ) 1 :=
    fun y => ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩
  set r0 := |z (-1)| with hr0
  have hr0pos : 0 < r0 := abs_pos.2 hz0.ne
  -- near `-1`: `z < 0` and `H > H(-1)/2`
  obtain ⟨δz, hδz, hδz'⟩ := Metric.continuousWithinAt_iff.1 (hz (-1) hm1) (r0 / 2)
    (by positivity)
  obtain ⟨δH, hδH, hδH'⟩ := Metric.continuousWithinAt_iff.1 (hH (-1) hm1) (H (-1) / 2)
    (by positivity)
  set δ := min (min δz δH / 2) 1 with hδ
  have hδpos : 0 < δ := by positivity
  have hnear : ∀ ξ ∈ Icc (-1 : ℝ) 1, ξ ≤ -1 + δ → z ξ < 0 ∧ H (-1) / 2 < H ξ := by
    intro ξ hξ hξδ
    have hd : dist ξ (-1) < min δz δH := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hξ.1])]
      have : δ ≤ min δz δH / 2 := min_le_left _ _
      have : 0 < min δz δH := by positivity
      linarith
    have h1 := hδz' hξ (lt_of_lt_of_le hd (min_le_left _ _))
    have h2 := hδH' hξ (lt_of_lt_of_le hd (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    have hzr : z (-1) = -r0 := by rw [hr0, abs_of_neg hz0, neg_neg]
    constructor
    · have := (abs_lt.1 h1).2
      linarith
    · have := (abs_lt.1 h2).1
      linarith
  -- away from `-1`: `|z| ≤ b < r0`
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hKne : (Icc (-1 + δ) 1).Nonempty := ⟨1, by constructor <;> linarith⟩
  have hKsub : Icc (-1 + δ) 1 ⊆ Icc (-1) 1 := Icc_subset_Icc (by linarith) le_rfl
  obtain ⟨ξm, hξm, hξmax⟩ := isCompact_Icc.exists_isMaxOn hKne ((hz.mono hKsub).abs)
  set b := |z ξm| with hb
  have hb0 : 0 ≤ b := abs_nonneg _
  have hbr : b < r0 := hmax ξm ⟨by linarith [hξm.1], hξm.2⟩
  have hfar : ∀ ξ ∈ Icc (-1 + δ) 1, |z ξ| ≤ b := fun ξ hξ => hξmax hξ
  -- the level `a` between `b` and `r0`, held near `-1`
  set a := (b + r0) / 2 with ha
  have hapos : 0 < a := by positivity
  have hba : b < a := by linarith
  obtain ⟨δa, hδa, hδa'⟩ := Metric.continuousWithinAt_iff.1 (hz (-1) hm1) (r0 - a)
    (by linarith)
  have hneara : ∀ ξ ∈ Icc (-1 : ℝ) 1, ξ + 1 < δa → a < |z ξ| := by
    intro ξ hξ hξδ
    have hd : dist ξ (-1) < δa := by
      rw [Real.dist_eq, abs_of_nonneg (by linarith [hξ.1])]
      linarith
    have h1 := hδa' hξ hd
    rw [Real.dist_eq, abs_sub_comm] at h1
    have := abs_sub_abs_le_abs_sub (z (-1)) (z ξ)
    linarith
  -- the window `[π - ε, π]`
  set ε := min 1 (min δa δ) with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε ≤ δ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hεa : ε ≤ δa := le_trans (min_le_right _ _) (min_le_left _ _)
  have hwin : ∀ y ∈ Icc (π - ε) π, Real.cos y + 1 ≤ ε / 2 := by
    intro y hy
    have h := cos_le_neg_one_add y
    have h1 : (π - y) ^ 2 ≤ ε := by
      have h0 : 0 ≤ π - y := by linarith [hy.2]
      have h2 : π - y ≤ ε := by linarith [hy.1]
      nlinarith
    linarith
  -- the bound of `H`
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
  set M := max C 0 + 1 with hM
  have hMpos : 0 < M := by positivity
  have hHM : ∀ ξ ∈ Icc (-1 : ℝ) 1, |H ξ| ≤ M := fun ξ hξ => by
    have h1 := hC ξ hξ
    rw [Real.norm_eq_abs] at h1
    have : C ≤ max C 0 := le_max_left _ _
    linarith
  -- pointwise bounds
  have hP1 : ∀ k : ℕ, ∀ y : ℝ,
      H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) ≤ M * b ^ (2 * k + 1) := by
    intro k y
    have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
    rcases le_or_gt (Real.cos y) (-1 + δ) with hc | hc
    · obtain ⟨hzn, hHp⟩ := hnear _ (hcosI y) hc
      have h1 : z (Real.cos y) ^ (2 * k + 1) < 0 := hodd.pow_neg_iff.2 hzn
      have h2 : 0 < H (Real.cos y) := by linarith
      have h3 : H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) < 0 := mul_neg_of_pos_of_neg h2 h1
      have h4 : 0 ≤ M * b ^ (2 * k + 1) := by positivity
      linarith
    · have hz' := hfar _ ⟨hc.le, (hcosI y).2⟩
      have hH' := hHM _ (hcosI y)
      calc H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1)
          ≤ |H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1)| := le_abs_self _
        _ = |H (Real.cos y)| * |z (Real.cos y)| ^ (2 * k + 1) := by rw [abs_mul, abs_pow]
        _ ≤ M * b ^ (2 * k + 1) :=
          mul_le_mul hH' (pow_le_pow_left₀ (abs_nonneg _) hz' _) (by positivity) hMpos.le
  have hP2 : ∀ k : ℕ, ∀ y ∈ Icc (π - ε) π,
      H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) ≤ -(H (-1) / 2 * a ^ (2 * k + 1)) := by
    intro k y hy
    have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
    have hw := hwin y hy
    obtain ⟨hzn, hHp⟩ := hnear _ (hcosI y) (by linarith)
    have hza := hneara _ (hcosI y) (by linarith)
    have hzeq : z (Real.cos y) ^ (2 * k + 1) = -(|z (Real.cos y)| ^ (2 * k + 1)) := by
      rw [abs_of_neg hzn, hodd.neg_pow, neg_neg]
    rw [hzeq, mul_neg, neg_le_neg_iff]
    exact mul_le_mul hHp.le (pow_le_pow_left₀ hapos.le hza.le _) (by positivity) (by linarith)
  -- the integral
  have hcont : ∀ k : ℕ, Continuous fun y => H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) :=
    fun k => (hH.comp_continuous Real.continuous_cos hcosI).mul
      ((hz.comp_continuous Real.continuous_cos hcosI).pow _)
  have hint : ∀ k : ℕ, ∫ y in (-π)..π, H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) ≤
      (2 * π) * (M * b ^ (2 * k + 1)) - ε * (H (-1) / 2 * a ^ (2 * k + 1)) := by
    intro k
    have hpi := Real.pi_pos
    have hpi3 := Real.two_le_pi
    have hI : ∀ a b : ℝ, IntervalIntegrable
        (fun y => H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1)) volume a b :=
      fun a b => (hcont k).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := π - ε) (hI _ _) (hI _ _)]
    have h1 : ∫ y in (-π)..(π - ε), H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) ≤
        ∫ y in (-π)..(π - ε), M * b ^ (2 * k + 1) :=
      intervalIntegral.integral_mono_on (by linarith) (hI _ _) intervalIntegrable_const
        fun y _ => hP1 k y
    have h2 : ∫ y in (π - ε)..π, H (Real.cos y) * z (Real.cos y) ^ (2 * k + 1) ≤
        ∫ y in (π - ε)..π, -(H (-1) / 2 * a ^ (2 * k + 1)) :=
      intervalIntegral.integral_mono_on (by linarith) (hI _ _) intervalIntegrable_const
        (hP2 k)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1 h2
    have h3 : 0 ≤ M * b ^ (2 * k + 1) := by positivity
    nlinarith
  -- for large `k` the negative part wins
  have hq : b / a < 1 := (div_lt_one hapos).2 hba
  have hq0 : 0 ≤ b / a := div_nonneg hb0 hapos.le
  have hpi := Real.pi_pos
  have htarget : 0 < ε * (H (-1) / 2) / (2 * π * M) := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one htarget hq
  refine ⟨N, fun k hk => lt_of_le_of_lt (hint k) ?_⟩
  have hpow : (b / a) ^ (2 * k + 1) < ε * (H (-1) / 2) / (2 * π * M) :=
    lt_of_le_of_lt (pow_le_pow_of_le_one hq0 hq.le (by omega)) hN
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hpow
  nlinarith

/-! ## `prop:positivity-threshold` -/

/-- **Below the threshold the axis coefficients at large even `n` are negative**: for
`0 < ν < 1/8`, `κ^M(n, 0) = (2π)⁻¹ ∫_{-π}^{π} H(cos y) z(cos y)^{n-1} dy < 0` for every large
even `n`. -/
theorem mehrstellenKernelNu_axis_neg {ν : ℝ} (hν : 0 < ν) (hν8 : ν < 1 / 8)
    (hsum : Summable (mehrstellenKernelNu ν)) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n → mehrstellenKernelNu ν ![(n : ℤ), 0] < 0 := by
  have hAQ : ∀ y : ℝ, |mQ ν (Real.cos y)| < mA ν (Real.cos y) := fun y =>
    abs_mQ_lt_mA hν ⟨Real.neg_one_le_cos y, Real.cos_le_one y⟩
  set a : ℤ → ℝ → ℝ := fun n y =>
    lcoef (mA ν (Real.cos y)) (mQ ν (Real.cos y)) (mb (Real.cos y)) n with ha
  have hline := integral_coeff_line hsum (a := a) (fun y => summable_lcoef (hAQ y) _)
    (fun x y => by
      rw [gridFourier_mehrstellenKernelNu hν]
      exact hasSum_lcoef (hAQ y) _ x)
  obtain ⟨N0, hN0⟩ := eventually_integral_neg (continuousOn_zf hν) (continuousOn_Hf hν)
    (zf_neg_one_neg hν hν8) (Hf_neg_one_pos hν hν8) fun ξ hξ => abs_zf_lt hν hν8 hξ
  refine ⟨2 * N0 + 2, fun n hn hev => ?_⟩
  obtain ⟨m, rfl⟩ := hev
  have hk : N0 ≤ m - 1 := by omega
  have hidx : ((m + m : ℕ) : ℤ) = ((2 * (m - 1) + 1 : ℕ) : ℤ) + 1 := by omega
  rw [hidx]
  have h1 := hline (((2 * (m - 1) + 1 : ℕ) : ℤ) + 1)
  simp only [ha, lcoef_succ_eq] at h1
  rw [integral_complex_ofReal] at h1
  have h2 : ∫ y in Icc (-π) π, Hf ν (Real.cos y) * zf ν (Real.cos y) ^ (2 * (m - 1) + 1) =
      2 * π * mehrstellenKernelNu ν ![((2 * (m - 1) + 1 : ℕ) : ℤ) + 1, 0] := by
    exact_mod_cast h1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by linarith [Real.pi_pos])] at h2
  have h3 := hN0 (m - 1) hk
  rw [h2] at h3
  have hpi := Real.pi_pos
  nlinarith

/-- **`prop:positivity-threshold`.** `κ^M_t` is a probability iff `ν_h ≥ 1/8`, that is
`ρ ≤ 2√2`; for `0 < ν_h < 1/8`, `κ^M_t(n, 0) < 0` at every large even `n`. -/
theorem positivity_threshold {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    (IsProbKernel (mehrstellenKernel h t) ↔ 1 / 8 ≤ t ^ 2 / h ^ 2) ∧
      (1 / 8 ≤ t ^ 2 / h ^ 2 ↔ h / t ≤ 2 * Real.sqrt 2) ∧
      (t ^ 2 / h ^ 2 < 1 / 8 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
        mehrstellenKernel h t ![(n : ℤ), 0] < 0) := by
  have hν0 : 0 < t ^ 2 / h ^ 2 := by positivity
  obtain ⟨-, -, -, -, h5, -, hsum, hsum1, -, -, -⟩ := full_mehrstellen_1 hh ht
  have hc : t ^ 2 / h ^ 2 < 1 / 8 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      mehrstellenKernel h t ![(n : ℤ), 0] < 0 := fun h8 =>
    mehrstellenKernelNu_axis_neg hν0 h8 hsum
  refine ⟨⟨fun hP => ?_, fun h8 => ?_⟩, h5, hc⟩
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hc hlt
    have h1 := hN (2 * N) (by omega) (even_two_mul N)
    have h2 := hP.1 ![((2 * N : ℕ) : ℤ), 0]
    linarith
  · have hinv := (mehrstellen_splitting hh ht).2.2.2.2.2.2.2 h8
    refine ⟨fun n => ?_, hsum, hsum1⟩
    change 0 ≤ kconv (mehrstellenInverse (t ^ 2 / h ^ 2)) mehrstellenBKernel n
    exact tsum_nonneg fun m => mul_nonneg (hinv m) (isProbKernel_mehrstellenBKernel.1 _)

end Pyramids
