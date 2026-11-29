/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Computation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `prop:ring-quadrature`: Bessel functions and the ring

Blueprint: `blueprint/src/parts/07-computation.tex`, `prop:ring-quadrature`. Phase 5, wave 1b.

`J_n` is its power series (`besselJ`), and the two classical facts the printed proof cites are
proved here from it.

* **Poisson's integral** (`poisson_integral`): with `I(k) := ∫_0^π cos^{2k}θ sin^{2n}θ dθ`, one
  integration by parts gives `(2n + 2k + 2)I(k+1) = (2k + 1)I(k)` (`poissonI_succ`), so
  `I(k) = I(0)(2k)! n!/(4^k k!(n+k)!)`; integrating the cosine series termwise,
  `(z/2)^n ∫_0^π cos(z cos θ) sin^{2n}θ dθ = I(0) n! J_n(z)`. Hence
  `|J_n(z)| ≤ (|z|/2)^n/n!` (`abs_besselJ_le`).
* **Jacobi–Anger on the ring** (`hasSum_ring_modes`): `e^{iz cos φ}` is the product of two
  exponential series, `∑_{a,b} (iz/2)^{a+b}/(a!b!) e^{i(a-b)φ}` (`hasSum_exp_cos`). Averaged over
  the ring, `e^{i(a-b)φ_j}` keeps the classes `N ∣ a - b` (`sum_range_exp_ring`), and summing along
  each difference `d = a - b` (`diffEquiv`) gives `∑_{d ∈ ℤ} i^{|d|} J_{|d|}(z) [N ∣ d] e^{idφ₀}`.
-/

namespace Pyramids

section Poisson

open Real MeasureTheory
open scoped Nat

/-! ## The Bessel series -/

/-- The terms of the series of `J_n(z)`. -/
theorem besselJ_term_bound (n : ℕ) (z : ℝ) (k : ℕ) :
    |(-1) ^ k * (z / 2) ^ (2 * k + n) / ((k ! : ℝ) * (n + k)!)| ≤
      (|z| / 2) ^ n * ((z / 2) ^ 2) ^ k / k ! := by
  rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_mul, Nat.abs_cast,
    Nat.abs_cast, abs_pow, pow_add, pow_mul, abs_div, abs_two]
  have h1 : (1 : ℝ) ≤ (n + k)! := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero _)
  have hk : (0 : ℝ) < k ! := by exact_mod_cast Nat.factorial_pos k
  have hsq : (|z| / 2) ^ 2 = (z / 2) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  rw [hsq]
  rw [div_le_div_iff₀ (by positivity) hk]
  have : 0 ≤ ((z / 2) ^ 2) ^ k * (|z| / 2) ^ n * (k ! : ℝ) := by positivity
  nlinarith

theorem summable_besselJ_term (n : ℕ) (z : ℝ) :
    Summable fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k + n) / ((k ! : ℝ) * (n + k)!) := by
  refine Summable.of_norm_bounded (g := fun k => (|z| / 2) ^ n * ((z / 2) ^ 2) ^ k / k !) ?_
    (fun k => besselJ_term_bound n z k)
  simp_rw [mul_div_assoc]
  exact (Real.summable_pow_div_factorial _).mul_left _

theorem hasSum_besselJ (n : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ => (-1) ^ k * (z / 2) ^ (2 * k + n) / ((k ! : ℝ) * (n + k)!))
      (besselJ n z) :=
  (summable_besselJ_term n z).hasSum

/-! ## Poisson's integral -/

/-- `I(k) := ∫_0^π cos^{2k} θ sin^{2n} θ dθ`. -/
noncomputable def poissonI (n k : ℕ) : ℝ := ∫ θ in (0 : ℝ)..π, cos θ ^ (2 * k) * sin θ ^ (2 * n)

/-- `(2n + 2k + 2) I(k+1) = (2k + 1) I(k)`, by one integration by parts. -/
theorem poissonI_succ (n k : ℕ) :
    (2 * n + 2 * k + 2 : ℝ) * poissonI n (k + 1) = (2 * k + 1) * poissonI n k := by
  -- `u = cos^{2k+1}`, `v = sin^{2n+1}/(2n+1)`
  have hn : (2 * n + 1 : ℝ) ≠ 0 := by positivity
  have hu : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun θ => cos θ ^ (2 * k + 1))
      (-((2 * k + 1 : ℕ) : ℝ) * cos x ^ (2 * k) * sin x) x := by
    intro x _
    have h := (hasDerivAt_cos x).pow (2 * k + 1)
    rw [Nat.add_sub_cancel] at h
    exact h.congr_deriv (by push_cast; ring)
  have hv : ∀ x ∈ Set.uIcc (0 : ℝ) π, HasDerivAt (fun θ => sin θ ^ (2 * n + 1) / (2 * n + 1))
      (cos x * sin x ^ (2 * n)) x := by
    intro x _
    have h := ((hasDerivAt_sin x).pow (2 * n + 1)).div_const (2 * n + 1 : ℝ)
    rw [Nat.add_sub_cancel] at h
    exact h.congr_deriv (by push_cast; field_simp)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)
  simp only [sin_zero, sin_pi, zero_pow (by omega : 2 * n + 1 ≠ 0), zero_div, mul_zero,
    sub_zero] at hibp
  -- left side is `I(k+1)`
  have hL : ∫ x in (0 : ℝ)..π, cos x ^ (2 * k + 1) * (cos x * sin x ^ (2 * n)) =
      poissonI n (k + 1) := by
    unfold poissonI
    congr 1; funext x; ring
  -- right side
  have hR : ∫ x in (0 : ℝ)..π, -((2 * k + 1 : ℕ) : ℝ) * cos x ^ (2 * k) * sin x *
      (sin x ^ (2 * n + 1) / (2 * n + 1)) =
      -((2 * k + 1 : ℝ) / (2 * n + 1)) * (poissonI n k - poissonI n (k + 1)) := by
    unfold poissonI
    rw [← intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), ← intervalIntegral.integral_const_mul]
    congr 1; funext x
    have hs : sin x ^ 2 = 1 - cos x ^ 2 := by rw [← cos_sq_add_sin_sq x]; ring
    push_cast
    field_simp
    linear_combination (-(cos x ^ (2 * k) * sin x ^ (2 * n))) * hs
  rw [hL, zero_sub, hR] at hibp
  field_simp at hibp
  linear_combination hibp

theorem poissonI_zero_pos (n : ℕ) : 0 < poissonI n 0 := by
  unfold poissonI
  simp only [mul_zero, pow_zero, one_mul]
  exact integral_sin_pow_pos (2 * n)

/-- `I(k) = I(0) (2k)! n! / (4^k k! (n+k)!)`. -/
theorem poissonI_eq (n : ℕ) : ∀ k : ℕ, poissonI n k =
    poissonI n 0 * ((2 * k)! * n ! / (4 ^ k * k ! * (n + k)!) : ℝ)
  | 0 => by
    have : (n ! : ℝ) ≠ 0 := by positivity
    simp [this]
  | k + 1 => by
    have h := poissonI_succ n k
    rw [poissonI_eq n k] at h
    have hpos : (2 * n + 2 * k + 2 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hpos
    rw [h, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, show n + (k + 1) = (n + k) + 1 by ring,
      Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k), Nat.factorial_succ k,
      Nat.factorial_succ (n + k)]
    push_cast
    field_simp
    ring

/-- **Poisson's integral**: `(z/2)^n ∫_0^π cos(z cos θ) sin^{2n} θ dθ = I(0) n! J_n(z)`. -/
theorem poisson_integral (n : ℕ) (z : ℝ) :
    (z / 2) ^ n * ∫ θ in (0 : ℝ)..π, cos (z * cos θ) * sin θ ^ (2 * n) =
      poissonI n 0 * n ! * besselJ n z := by
  have hser : HasSum (fun k : ℕ => ∫ θ in (0 : ℝ)..π,
      (-1) ^ k * (z * cos θ) ^ (2 * k) / ((2 * k)! : ℝ) * sin θ ^ (2 * n))
      (∫ θ in (0 : ℝ)..π, cos (z * cos θ) * sin θ ^ (2 * n)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ => z ^ (2 * k) / ((2 * k)! : ℝ)) (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · exact (by fun_prop : Continuous fun θ : ℝ =>
        (-1) ^ k * (z * cos θ) ^ (2 * k) / ((2 * k)! : ℝ) * sin θ ^ (2 * n)).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      rw [Real.norm_eq_abs]
      simp only [abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
        mul_pow]
      have h1 : |cos θ| ^ (2 * k) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_cos_le_one θ)
      have h2 : |sin θ| ^ (2 * n) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_sin_le_one θ)
      have h3 : |z| ^ (2 * k) = z ^ (2 * k) := by rw [pow_mul, sq_abs, ← pow_mul]
      rw [h3]
      have hz : 0 ≤ z ^ (2 * k) := by rw [pow_mul]; positivity
      have hf : (0 : ℝ) < (2 * k)! := by exact_mod_cast Nat.factorial_pos _
      calc z ^ (2 * k) * |cos θ| ^ (2 * k) / ((2 * k)! : ℝ) * |sin θ| ^ (2 * n)
          ≤ z ^ (2 * k) * 1 / ((2 * k)! : ℝ) * 1 := by gcongr
        _ = z ^ (2 * k) / ((2 * k)! : ℝ) := by ring
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      refine Summable.of_nonneg_of_le (fun k => by rw [pow_mul]; positivity) (fun k => ?_)
        (Real.summable_pow_div_factorial (z ^ 2))
      rw [pow_mul]
      exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast Nat.factorial_pos k)
        (by exact_mod_cast Nat.factorial_le (by omega))
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have := (Real.hasSum_cos (z * cos θ)).mul_right (sin θ ^ (2 * n))
      exact this
  set I0 := poissonI n 0
  have hk : ∀ k : ℕ, ∫ θ in (0 : ℝ)..π,
      (-1) ^ k * (z * cos θ) ^ (2 * k) / ((2 * k)! : ℝ) * sin θ ^ (2 * n) =
      I0 * n ! * ((-1) ^ k * (z / 2) ^ (2 * k) / ((k ! : ℝ) * (n + k)!)) := by
    intro k
    have e : (fun θ => (-1) ^ k * (z * cos θ) ^ (2 * k) / ((2 * k)! : ℝ) * sin θ ^ (2 * n)) =
        fun θ => ((-1) ^ k * z ^ (2 * k) / ((2 * k)! : ℝ)) *
          (cos θ ^ (2 * k) * sin θ ^ (2 * n)) := by
      funext θ; rw [mul_pow]; ring
    rw [e, intervalIntegral.integral_const_mul]
    change _ * poissonI n k = _
    rw [poissonI_eq n k]
    have hf : ((2 * k)! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hf2 : ((k ! : ℝ) * (n + k)!) ≠ 0 := by positivity
    rw [div_pow, show (2 : ℝ) ^ (2 * k) = 4 ^ k by rw [pow_mul]; norm_num]
    field_simp
    rfl
  rw [funext hk] at hser
  have h1 := hser.mul_left ((z / 2) ^ n)
  have h2 := (hasSum_besselJ n z).mul_left (I0 * n !)
  refine h1.unique (h2.congr_fun fun k => ?_)
  rw [pow_add]
  ring

end Poisson


open scoped Nat

/-! ## The ring average and Jacobi–Anger -/

/-- `∑_{j<N} e^{id(φ₀ + 2Real.pij/N)} = N e^{idφ₀}` if `N ∣ d`, and `0` otherwise. -/
theorem sum_range_exp_ring {N : ℕ} (hN : N ≠ 0) (d : ℤ) (φ₀ : ℝ) :
    ∑ j ∈ Finset.range N,
        Complex.exp ((d : ℂ) * (((φ₀ + 2 * Real.pi * j / N : ℝ) : ℂ) * Complex.I)) =
      if (N : ℤ) ∣ d then (N : ℂ) * Complex.exp ((d : ℂ) * ((φ₀ : ℂ) * Complex.I)) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp N hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / N) with hζdef
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have e : ∀ j : ℕ, Complex.exp ((d : ℂ) * (((φ₀ + 2 * Real.pi * j / N : ℝ) : ℂ) * Complex.I)) =
      Complex.exp ((d : ℂ) * ((φ₀ : ℂ) * Complex.I)) * (ζ ^ d) ^ j := by
    intro j
    rw [← zpow_natCast, ← zpow_mul, hζdef, ← Complex.exp_int_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
  simp_rw [e]
  rw [← Finset.mul_sum]
  split_ifs with hd
  · have : ζ ^ d = 1 := (hζ.zpow_eq_one_iff_dvd d).2 hd
    simp [this, mul_comm]
  · have hne : ζ ^ d ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd d).1 h)
    rw [geom_sum_eq hne]
    have : (ζ ^ d) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [this, sub_self, zero_div, mul_zero]

/-- The product of the two exponential series:
`e^{iz cos φ} = ∑_{a,b} (iz/2)^{a+b}/(a! b!) e^{i(a-b)φ}`. -/
theorem hasSum_exp_cos (z θ : ℝ) :
    HasSum (fun p : ℕ × ℕ => (Complex.I * z / 2) ^ (p.1 + p.2) / ((p.1 ! : ℂ) * p.2 !) *
      Complex.exp ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)))
      (Complex.exp (((z * Real.cos θ : ℝ) : ℂ) * Complex.I)) := by
  set X : ℂ := Complex.I * z / 2 * Complex.exp ((θ : ℂ) * Complex.I) with hX
  set Y : ℂ := Complex.I * z / 2 * Complex.exp (-((θ : ℂ) * Complex.I)) with hY
  have hXs : HasSum (fun n : ℕ => X ^ n / (n ! : ℂ)) (Complex.exp X) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp X
  have hYs : HasSum (fun n : ℕ => Y ^ n / (n ! : ℂ)) (Complex.exp Y) := by
    rw [Complex.exp_eq_exp_ℂ]; exact NormedSpace.expSeries_div_hasSum_exp Y
  have hn : ∀ W : ℂ, Summable fun n : ℕ => ‖W ^ n / (n ! : ℂ)‖ := fun W =>
    (Real.summable_pow_div_factorial ‖W‖).congr fun n => by
      rw [norm_div, norm_pow, Complex.norm_natCast]
  have hprod : HasSum (fun p : ℕ × ℕ => X ^ p.1 / (p.1 ! : ℂ) * (Y ^ p.2 / (p.2 ! : ℂ)))
      (Complex.exp X * Complex.exp Y) := by
    have hs := summable_mul_of_summable_norm (f := fun n : ℕ => X ^ n / (n ! : ℂ))
      (g := fun n : ℕ => Y ^ n / (n ! : ℂ)) (hn X) (hn Y)
    have := tsum_mul_tsum_of_summable_norm (f := fun n : ℕ => X ^ n / (n ! : ℂ))
      (g := fun n : ℕ => Y ^ n / (n ! : ℂ)) (hn X) (hn Y)
    rw [hXs.tsum_eq, hYs.tsum_eq] at this
    rw [this]
    exact hs.hasSum
  rw [← Complex.exp_add] at hprod
  have hsum : X + Y = (((z * Real.cos θ : ℝ) : ℂ) * Complex.I) := by
    rw [hX, hY, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
    ring_nf
  rw [hsum] at hprod
  refine hprod.congr_fun fun p => ?_
  rw [hX, hY, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
  have e : Complex.exp ((p.1 : ℂ) * ((θ : ℂ) * Complex.I)) *
      Complex.exp ((p.2 : ℂ) * -((θ : ℂ) * Complex.I)) =
      Complex.exp ((((p.1 : ℤ) - p.2 : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [← e, pow_add]
  field_simp

/-- The equivalence `ℤ × ℕ ≃ ℕ × ℕ`, `(d, b) ↦ (b + |d|, b)` or `(b, b + |d|)`, whose first
coordinate is the difference `a - b`. -/
def diffEquiv : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := if 0 ≤ p.1 then (p.2 + p.1.natAbs, p.2) else (p.2, p.2 + p.1.natAbs)
  invFun p := ((p.1 : ℤ) - p.2, min p.1 p.2)
  left_inv p := by
    obtain ⟨d, b⟩ := p
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
    · simp only [Int.natAbs_natCast, Nat.cast_nonneg, if_true]
      ext <;> simp
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · have : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
        simp only [this, if_false, Int.natAbs_neg, Int.natAbs_natCast]
        ext <;> simp
  right_inv p := by
    obtain ⟨a, b⟩ := p
    rcases le_total b a with h | h
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : ((b + c : ℕ) : ℤ) - b = c := by push_cast; ring
      simp only [e, Nat.cast_nonneg, if_true, Int.natAbs_natCast]
      ext <;> simp
    · obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
      have e : (a : ℤ) - ((a + c : ℕ) : ℤ) = -(c : ℤ) := by push_cast; ring
      rcases Nat.eq_zero_or_pos c with rfl | hc
      · simp
      · have : ¬ (0 : ℤ) ≤ -(c : ℤ) := by omega
        simp only [e, this, if_false, Int.natAbs_neg, Int.natAbs_natCast]
        ext <;> simp

theorem diffEquiv_spec (p : ℤ × ℕ) :
    ((diffEquiv p).1 : ℤ) - (diffEquiv p).2 = p.1 ∧
      (diffEquiv p).1 + (diffEquiv p).2 = 2 * p.2 + p.1.natAbs ∧
      ((diffEquiv p).1 ! : ℂ) * (diffEquiv p).2 ! = (p.2 ! : ℂ) * (p.1.natAbs + p.2)! := by
  obtain ⟨d, b⟩ := p
  simp only [diffEquiv, Equiv.coe_fn_mk]
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simp only [Int.natAbs_natCast, Nat.cast_nonneg, if_true]
    refine ⟨by push_cast; ring, by ring, by rw [add_comm b, mul_comm]⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, neg_zero, le_refl, if_true, Int.natAbs_zero, add_zero, zero_add]
      exact ⟨by simp, by ring, trivial⟩
    · have : ¬ (0 : ℤ) ≤ -(m : ℤ) := by omega
      simp only [this, if_false, Int.natAbs_neg, Int.natAbs_natCast]
      refine ⟨by push_cast; ring, by ring, by rw [add_comm b]⟩

/-- The ring average of `e^{iz cos φ_j}`, in the Fourier modes. -/
theorem hasSum_ring_modes {N : ℕ} (hN : N ≠ 0) (z φ₀ : ℝ) :
    HasSum (fun d : ℤ => Complex.I ^ d.natAbs * (besselJ d.natAbs z : ℂ) *
        (if (N : ℤ) ∣ d then Complex.exp ((d : ℂ) * ((φ₀ : ℂ) * Complex.I)) else 0))
      ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
        Complex.exp (((z * Real.cos (φ₀ + 2 * Real.pi * j / N) : ℝ) : ℂ) * Complex.I)) := by
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set w : ℤ → ℂ := fun d =>
    if (N : ℤ) ∣ d then Complex.exp ((d : ℂ) * ((φ₀ : ℂ) * Complex.I)) else 0 with hw
  -- the average over the ring of the double series
  have h1 : HasSum (fun p : ℕ × ℕ => (Complex.I * z / 2) ^ (p.1 + p.2) / ((p.1 ! : ℂ) * p.2 !) *
      w ((p.1 : ℤ) - p.2))
      ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
        Complex.exp (((z * Real.cos (φ₀ + 2 * Real.pi * j / N) : ℝ) : ℂ) * Complex.I)) := by
    have := (hasSum_sum fun j (_ : j ∈ Finset.range N) =>
      hasSum_exp_cos z (φ₀ + 2 * Real.pi * j / N)).mul_left (N : ℂ)⁻¹
    refine this.congr_fun fun p => ?_
    rw [← Finset.mul_sum, sum_range_exp_ring hN, hw]
    simp only
    split_ifs
    · field_simp
    · simp
  -- by the difference `d = a - b`
  have h2 := (diffEquiv.hasSum_iff.2 h1).prod_fiberwise (g := fun d : ℤ =>
    Complex.I ^ d.natAbs * (besselJ d.natAbs z : ℂ) * w d) (fun d => ?_)
  · exact h2
  have hb := (Complex.hasSum_ofReal.2 (hasSum_besselJ d.natAbs z)).mul_left
    (Complex.I ^ d.natAbs * w d)
  change HasSum _ (Complex.I ^ d.natAbs * (besselJ d.natAbs z : ℂ) * w d)
  rw [show Complex.I ^ d.natAbs * (besselJ d.natAbs z : ℂ) * w d =
    Complex.I ^ d.natAbs * w d * (besselJ d.natAbs z : ℂ) by ring]
  refine hb.congr_fun fun b => ?_
  obtain ⟨s1, s2, s3⟩ := diffEquiv_spec (d, b)
  simp only [Function.comp_apply]
  rw [s1, s2, s3]
  have hI : (Complex.I * z / 2) ^ (2 * b + d.natAbs) =
      Complex.I ^ d.natAbs * ((-1) ^ b * ((z / 2 : ℝ) : ℂ) ^ (2 * b + d.natAbs)) := by
    rw [mul_div_assoc, mul_pow, pow_add, pow_mul, Complex.I_sq]
    push_cast
    ring
  rw [hI]
  push_cast
  ring

end Pyramids

namespace Pyramids

open scoped Nat
open Filter Asymptotics Topology

/-! ## Poisson's bound -/

/-- **`|J_n(z)| ≤ (|z|/2)^n/n!`**, from Poisson's integral. -/
theorem abs_besselJ_le (n : ℕ) (z : ℝ) : |besselJ n z| ≤ (|z| / 2) ^ n / n ! := by
  have hP := poisson_integral n z
  have hI0 := poissonI_zero_pos n
  set Q := ∫ θ in (0 : ℝ)..Real.pi, Real.cos (z * Real.cos θ) * Real.sin θ ^ (2 * n) with hQ
  have hint : |Q| ≤ poissonI n 0 := by
    have e : poissonI n 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ (2 * n) := by
      unfold poissonI; simp only [mul_zero, pow_zero, one_mul]
    rw [e, hQ]
    refine (intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_
    refine intervalIntegral.integral_mono_on Real.pi_pos.le ?_ ?_ fun θ _ => ?_
    · exact (by fun_prop : Continuous fun θ =>
        |Real.cos (z * Real.cos θ) * Real.sin θ ^ (2 * n)|).intervalIntegrable _ _
    · exact (by fun_prop : Continuous fun θ => Real.sin θ ^ (2 * n)).intervalIntegrable _ _
    · have hs : 0 ≤ Real.sin θ ^ (2 * n) := by rw [pow_mul]; positivity
      rw [abs_mul, abs_of_nonneg hs]
      exact mul_le_of_le_one_left hs (Real.abs_cos_le_one _)
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  have habs : (|z| / 2) ^ n * |Q| = poissonI n 0 * n ! * |besselJ n z| := by
    have := congrArg abs hP
    rwa [abs_mul, abs_mul, abs_mul, abs_of_pos hI0, abs_of_pos hf, abs_pow, abs_div,
      abs_two] at this
  have h1 : poissonI n 0 * (n ! * |besselJ n z|) ≤ poissonI n 0 * (|z| / 2) ^ n := by
    calc poissonI n 0 * (n ! * |besselJ n z|) = (|z| / 2) ^ n * |Q| := by rw [habs]; ring
      _ ≤ (|z| / 2) ^ n * poissonI n 0 := by gcongr
      _ = poissonI n 0 * (|z| / 2) ^ n := by ring
  have h2 := le_of_mul_le_mul_left h1 hI0
  rw [le_div_iff₀ hf]
  linarith

theorem pow_factorial_le_factorial_mul (N : ℕ) : ∀ k : ℕ, (N !) ^ k ≤ (k * N)!
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, show (k + 1) * N = k * N + N by ring]
    calc (N !) ^ k * N ! ≤ (k * N)! * N ! :=
          Nat.mul_le_mul_right _ (pow_factorial_le_factorial_mul N k)
      _ ≤ (k * N + N)! := Nat.le_of_dvd (Nat.factorial_pos _)
          (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

/-- `|J_{kN}(z)| ≤ x^k`, `x = (|z|/2)^N/N!`. -/
theorem abs_besselJ_mul_le (N k : ℕ) (z : ℝ) :
    |besselJ (k * N) z| ≤ ((|z| / 2) ^ N / N !) ^ k := by
  refine (abs_besselJ_le _ z).trans ?_
  have h1 : (0 : ℝ) < ((N !) ^ k : ℕ) := by exact_mod_cast pow_pos (Nat.factorial_pos N) k
  have h2 : (((N !) ^ k : ℕ) : ℝ) ≤ ((k * N)! : ℕ) := by
    exact_mod_cast pow_factorial_le_factorial_mul N k
  push_cast at h1 h2
  calc (|z| / 2) ^ (k * N) / ((k * N)! : ℝ) ≤ (|z| / 2) ^ (k * N) / ((N !) ^ k : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) h1 h2
    _ = ((|z| / 2) ^ N / N !) ^ k := by ring

/-! ## (1) -/

theorem ringError_eq (N : ℕ) (z φ₀ : ℝ) :
    ringError N z φ₀ = besselJ 0 z -
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N)) := by
  unfold ringError ringExponent; ring

/-- **`prop:ring-quadrature`(1).** For even `N ≥ 2`,
`E_N(z, φ₀) = -2 ∑_{n ≥ 1} (-1)^{nN/2} J_{nN}(z) cos(nNφ₀)`. -/
theorem ring_quadrature_1 {N : ℕ} (hN : 2 ≤ N) (hNe : Even N) (z φ₀ : ℝ) :
    HasSum (fun n : ℕ => -2 * ((-1 : ℝ) ^ ((n + 1) * (N / 2)) * besselJ ((n + 1) * N) z *
      Real.cos (((n + 1) * N : ℕ) * φ₀))) (ringError N z φ₀) := by
  have hN0 : N ≠ 0 := by omega
  obtain ⟨M, hM⟩ := hNe
  have hM2 : N / 2 = M := by omega
  set S := ((N : ℂ)⁻¹ * ∑ j ∈ Finset.range N,
        Complex.exp (((z * Real.cos (φ₀ + 2 * Real.pi * j / N) : ℝ) : ℂ) * Complex.I)) with hS
  have H := (hasSum_ring_modes hN0 z φ₀).nat_add_neg
  set h : ℕ → ℝ := fun n => if N ∣ n then 2 * (-1) ^ (n / 2) * besselJ n z * Real.cos (n * φ₀)
    else 0 with hh
  have H1 : HasSum (fun n : ℕ => ((h n : ℝ) : ℂ)) (S + (besselJ 0 z : ℂ)) := by
    convert H using 1
    · funext n
      simp only [hh, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg, Int.cast_natCast, dvd_neg,
        Int.natCast_dvd_natCast]
      split_ifs with hd
      · obtain ⟨c, rfl⟩ := hd
        have hn2 : N * c = 2 * (M * c) := by rw [hM]; ring
        have hI : Complex.I ^ (N * c) = ((-1 : ℝ) ^ (N * c / 2) : ℝ) := by
          rw [hn2, Nat.mul_div_cancel_left _ (by norm_num), pow_mul, Complex.I_sq]
          push_cast; ring
        rw [hI, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cos,
          Complex.cos]
        push_cast
        ring_nf
      · simp
    all_goals first | rfl | (rw [hS]; push_cast; simp)
  have H2 := Complex.reCLM.hasSum H1
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.add_re] at H2
  have hSre : S.re = (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N)) := by
    rw [hS, show ((N : ℂ))⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul,
      Complex.re_sum]
    simp only [Complex.exp_ofReal_mul_I_re]
  have h0 : h 0 = 2 * besselJ 0 z := by simp [hh]
  have H3 := (hasSum_nat_add_iff' 1).2 H2
  simp only [Finset.range_one, Finset.sum_singleton, h0] at H3
  -- keep the multiples of `N`
  set ι : ℕ → ℕ := fun m => (m + 1) * N - 1 with hι
  have hinj : Function.Injective ι := by
    intro a b hab
    simp only [hι] at hab
    have h1 : (a + 1) * N = (b + 1) * N := by
      have : 1 ≤ (a + 1) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
      have : 1 ≤ (b + 1) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
      omega
    have := Nat.eq_of_mul_eq_mul_right (by omega) h1
    omega
  have hsupp : ∀ n, n ∉ Set.range ι → h (n + 1) = 0 := by
    intro n hn
    simp only [hh]
    rw [if_neg]
    rintro ⟨c, hc⟩
    apply hn
    refine ⟨c - 1, ?_⟩
    have hc1 : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | h
      · simp at hc
      · exact h
    simp only [hι]
    rw [show c - 1 + 1 = c by omega, mul_comm, ← hc]
    omega
  have H4 := ((hinj.hasSum_iff hsupp).2 H3).neg
  rw [show -(S.re + besselJ 0 z - 2 * besselJ 0 z) = besselJ 0 z - S.re by ring] at H4
  rw [ringError_eq, ← hSre]
  refine H4.congr_fun fun m => ?_
  simp only [Function.comp_apply, hι, hh]
  have e1 : (m + 1) * N - 1 + 1 = (m + 1) * N := by
    have : 1 ≤ (m + 1) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  rw [e1, if_pos (Dvd.intro_left _ rfl)]
  have e2 : (m + 1) * N / 2 = (m + 1) * (N / 2) := by
    rw [hM2, hM, show (m + 1) * (M + M) = 2 * ((m + 1) * M) by ring,
      Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e2]
  push_cast
  ring


/-! ## (2) -/

theorem abs_ringError_le_two {N : ℕ} (hN : 2 ≤ N) (z φ₀ : ℝ) : |ringError N z φ₀| ≤ 2 := by
  rw [ringError_eq]
  have hJ : |besselJ 0 z| ≤ 1 := by
    have := abs_besselJ_le 0 z
    simpa using this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hm : |(N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N))|
      ≤ 1 := by
    rw [abs_mul, abs_inv, abs_of_pos hN0, inv_mul_le_iff₀ hN0, mul_one]
    calc |∑ j ∈ Finset.range N, Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N))|
        ≤ ∑ j ∈ Finset.range N, |Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range N, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ => Real.abs_cos_le_one _
      _ = N := by simp
  calc |besselJ 0 z - _| ≤ |besselJ 0 z| + |_| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add hJ hm
    _ = 2 := by norm_num

/-- The terms of (1) are at most `2x^{n+1}`. -/
theorem abs_ring_term_le (N n : ℕ) (z φ₀ : ℝ) :
    |-2 * ((-1 : ℝ) ^ ((n + 1) * (N / 2)) * besselJ ((n + 1) * N) z *
      Real.cos (((n + 1) * N : ℕ) * φ₀))| ≤ 2 * ((|z| / 2) ^ N / N !) ^ (n + 1) := by
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
  have h1 := abs_besselJ_mul_le N (n + 1) z
  have h2 := Real.abs_cos_le_one (((n + 1) * N : ℕ) * φ₀)
  have h3 := abs_nonneg (besselJ ((n + 1) * N) z)
  nlinarith [abs_nonneg (Real.cos (((n + 1) * N : ℕ) * φ₀))]

theorem abs_ringError_le_geom {N : ℕ} (hN : 2 ≤ N) (hNe : Even N) (z φ₀ : ℝ)
    (hx : (|z| / 2) ^ N / N ! < 1) :
    |ringError N z φ₀| ≤ 2 * ((|z| / 2) ^ N / N !) / (1 - (|z| / 2) ^ N / N !) := by
  set x := (|z| / 2) ^ N / N ! with hxdef
  have hx0 : 0 ≤ x := by positivity
  have hg : HasSum (fun n : ℕ => 2 * x ^ (n + 1)) (2 * x / (1 - x)) := by
    have := (hasSum_geometric_of_lt_one hx0 hx).mul_left (2 * x)
    rw [div_eq_mul_inv]
    exact this.congr_fun fun n => by ring
  have := (ring_quadrature_1 hN hNe z φ₀).norm_le_of_bounded hg fun n => by
    rw [Real.norm_eq_abs]; exact abs_ring_term_le N n z φ₀
  rwa [Real.norm_eq_abs] at this

/-- `x ≤ (e|z|/2N)^N`, from `N^N/N! ≤ e^N`. -/
theorem pow_div_factorial_le_ring {N : ℕ} (hN : 1 ≤ N) (z : ℝ) :
    (|z| / 2) ^ N / N ! ≤ (Real.exp 1 * |z| / (2 * N)) ^ N := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hf : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos N
  have he := Real.pow_div_factorial_le_exp (x := (N : ℝ)) hNpos.le N
  rw [← Real.exp_one_pow, div_le_iff₀ hf] at he
  have ha : 0 ≤ (|z| / 2) ^ N := by positivity
  have e : (Real.exp 1 * |z| / (2 * N)) ^ N = (|z| / 2) ^ N * Real.exp 1 ^ N / (N : ℝ) ^ N := by
    rw [← mul_pow, ← div_pow]
    congr 1
    field_simp
    try ring
  rw [e, div_le_div_iff₀ hf (by positivity)]
  calc (|z| / 2) ^ N * (N : ℝ) ^ N ≤ (|z| / 2) ^ N * (Real.exp 1 ^ N * N !) := by gcongr
    _ = (|z| / 2) ^ N * Real.exp 1 ^ N * N ! := by ring

/-- **`prop:ring-quadrature`(2).** With `x := (|z|/2)^N/N!`, `|E_N(z, φ₀)| ≤ 2x/(1-x)` whenever
`x < 1`; and for every `R > 0` with `N ≥ eR`, `sup_{|z| ≤ R, φ₀} |E_N(z, φ₀)| ≤ 4(eR/2N)^N`. The
first conjunct, `|E_N| ≤ 2` everywhere, makes the `⨆` of (3) bounded above. -/
theorem ring_quadrature_2 {N : ℕ} (hN : 2 ≤ N) (hNe : Even N) :
    (∀ z φ₀ : ℝ, |ringError N z φ₀| ≤ 2) ∧
    (∀ z φ₀ : ℝ, (|z| / 2) ^ N / N.factorial < 1 →
      |ringError N z φ₀| ≤
        2 * ((|z| / 2) ^ N / N.factorial) / (1 - (|z| / 2) ^ N / N.factorial)) ∧
      ∀ R : ℝ, 0 < R → Real.exp 1 * R ≤ N → ∀ z φ₀ : ℝ, |z| ≤ R →
        |ringError N z φ₀| ≤ 4 * (Real.exp 1 * R / (2 * N)) ^ N := by
  refine ⟨fun z φ₀ => abs_ringError_le_two hN z φ₀,
    fun z φ₀ hx => abs_ringError_le_geom hN hNe z φ₀ hx, fun R hR hRN z φ₀ hz => ?_⟩
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set x := (|z| / 2) ^ N / N ! with hxdef
  set r := Real.exp 1 * R / (2 * N) with hr
  have hx0 : 0 ≤ x := by positivity
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by
    rw [hr, div_le_iff₀ (by positivity)]; linarith
  have hxr : x ≤ r ^ N := by
    refine (pow_div_factorial_le_ring (by omega) z).trans ?_
    rw [hr]
    gcongr
  have hrN : r ^ N ≤ 1 / 4 := by
    calc r ^ N ≤ (1 / 2) ^ N := pow_le_pow_left₀ hr0 hr2 N
      _ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hN
      _ = 1 / 4 := by norm_num
  have hx1 : x < 1 := by linarith
  refine (abs_ringError_le_geom hN hNe z φ₀ hx1).trans ?_
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-! ## (3) -/

/-- `|J_N(z) - (z/2)^N/N!| ≤ (|z|/2)^N/N! · e^{z²/4}/(N + 1)`. -/
theorem abs_besselJ_sub_lead (N : ℕ) (z : ℝ) :
    |besselJ N z - (z / 2) ^ N / N !| ≤
      (|z| / 2) ^ N / N ! * (Real.exp (z ^ 2 / 4) / (N + 1)) := by
  set y := z ^ 2 / 4 with hy
  have hy0 : 0 ≤ y := by positivity
  have H := (hasSum_nat_add_iff' 1).2 (hasSum_besselJ N z)
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, one_mul, mul_zero, zero_add,
    Nat.factorial_zero, Nat.cast_one, add_zero] at H
  have hexp : HasSum (fun n : ℕ => y ^ n / n !) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp y
  have hexp1 := (hasSum_nat_add_iff' 1).2 hexp
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one] at hexp1
  set c := (|z| / 2) ^ N / N ! / (N + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hg := hexp1.mul_left c
  have hb := H.norm_le_of_bounded hg fun k => by
    rw [Real.norm_eq_abs]
    simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast,
      abs_two]
    have hf1 : (0 : ℝ) < (k + 1)! := by exact_mod_cast Nat.factorial_pos _
    have hfN : (0 : ℝ) < N ! := by exact_mod_cast Nat.factorial_pos _
    have hfac : (N ! : ℝ) * (N + 1) ≤ (N + (k + 1))! := by
      have h1 : (N + 1)! ≤ (N + (k + 1))! := Nat.factorial_le (by omega)
      have h2 : ((N + 1)! : ℝ) = (N + 1) * N ! := by
        rw [Nat.factorial_succ]; push_cast; ring
      have h3 : ((N + 1)! : ℝ) ≤ (N + (k + 1))! := by exact_mod_cast h1
      linarith
    have hpow : (|z| / 2) ^ (2 * (k + 1) + N) = (|z| / 2) ^ N * y ^ (k + 1) := by
      have hy' : y = (|z| / 2) ^ 2 := by rw [hy, div_pow, sq_abs]; norm_num
      rw [hy', ← pow_mul, ← pow_add, add_comm]
    rw [hpow, hc]
    rw [div_le_iff₀ (by positivity)]
    have hyk : 0 ≤ y ^ (k + 1) := by positivity
    have hzN : 0 ≤ (|z| / 2) ^ N := by positivity
    field_simp
    have : (|z| / 2) ^ N * y ^ (k + 1) * ((N ! : ℝ) * (N + 1)) ≤
        (|z| / 2) ^ N * y ^ (k + 1) * (N + (k + 1))! := by gcongr
    nlinarith
  rw [Real.norm_eq_abs] at hb
  calc |besselJ N z - (z / 2) ^ N / N !| ≤ c * (Real.exp y - 1) := hb
    _ ≤ c * Real.exp y := by nlinarith
    _ = (|z| / 2) ^ N / N ! * (Real.exp (z ^ 2 / 4) / (N + 1)) := by rw [hc, hy]; ring

/-- The terms of (1) after the first total at most `2x²/(1 - x)`. -/
theorem abs_ringError_sub_first {N : ℕ} (hN : 2 ≤ N) (hNe : Even N) (z φ₀ : ℝ)
    (hx : (|z| / 2) ^ N / N ! < 1) :
    |ringError N z φ₀ - -2 * ((-1 : ℝ) ^ (N / 2) * besselJ N z * Real.cos (N * φ₀))| ≤
      2 * ((|z| / 2) ^ N / N !) ^ 2 / (1 - (|z| / 2) ^ N / N !) := by
  set x := (|z| / 2) ^ N / N ! with hxdef
  have hx0 : 0 ≤ x := by positivity
  have H := (hasSum_nat_add_iff' 1).2 (ring_quadrature_1 hN hNe z φ₀)
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, one_mul] at H
  have hg : HasSum (fun n : ℕ => 2 * x ^ (n + 1 + 1)) (2 * x ^ 2 / (1 - x)) := by
    have := (hasSum_geometric_of_lt_one hx0 hx).mul_left (2 * x ^ 2)
    rw [div_eq_mul_inv]
    exact this.congr_fun fun n => by ring
  have := H.norm_le_of_bounded hg fun n => by
    rw [Real.norm_eq_abs]; exact abs_ring_term_le N (n + 1) z φ₀
  rw [Real.norm_eq_abs] at this
  convert this using 3

/-- **`prop:ring-quadrature`(3).** At fixed `z ≠ 0`, as `N = 2m → ∞`:
`sup_{φ₀} |E_N(z, φ₀)| ∼ 2|J_N(z)|`, `2|J_N(z)| ∼ 2(z/2)^N/N!`, and `2|J_N(z)|` is `o(N^{-k})`
for every `k` and `o(r^N)` for every `r > 0`. -/
theorem ring_quadrature_3 {z : ℝ} (hz : z ≠ 0) :
    (fun m : ℕ => ⨆ φ₀ : ℝ, |ringError (2 * m) z φ₀|) ~[atTop]
        (fun m : ℕ => 2 * |besselJ (2 * m) z|) ∧
      (fun m : ℕ => 2 * |besselJ (2 * m) z|) ~[atTop]
        (fun m : ℕ => 2 * (z / 2) ^ (2 * m) / ((2 * m).factorial : ℝ)) ∧
      (∀ k : ℕ, (fun m : ℕ => 2 * |besselJ (2 * m) z|) =o[atTop]
        fun m : ℕ => (((2 * m : ℕ) : ℝ)⁻¹) ^ k) ∧
      ∀ r : ℝ, 0 < r → (fun m : ℕ => 2 * |besselJ (2 * m) z|) =o[atTop]
        fun m : ℕ => r ^ (2 * m) := by
  set c0 := Real.exp (z ^ 2 / 4) with hc0
  have hc0pos : 0 < c0 := Real.exp_pos _
  set x : ℕ → ℝ := fun m => (|z| / 2) ^ (2 * m) / ((2 * m) ! : ℝ) with hxdef
  have hxpos : ∀ m, 0 < x m := fun m => by
    have : 0 < |z| := abs_pos.2 hz
    simp only [hxdef]; positivity
  have h2m : Tendsto (fun m : ℕ => 2 * m) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun m hm => by omega⟩
  have hx0 : Tendsto x atTop (𝓝 0) :=
    (FloorSemiring.tendsto_pow_div_factorial_atTop (|z| / 2)).comp h2m
  have hlead : ∀ m, (z / 2) ^ (2 * m) / ((2 * m) ! : ℝ) = x m := fun m => by
    simp only [hxdef, pow_mul, div_pow, sq_abs]
  -- `|J - x| ≤ x c0/(2m+1)`
  have hJ : ∀ m, |besselJ (2 * m) z - x m| ≤ x m * (c0 / (2 * m + 1)) := fun m => by
    have := abs_besselJ_sub_lead (2 * m) z
    rw [hlead m] at this
    simpa [hxdef, hc0] using this
  have hcN : Tendsto (fun m : ℕ => c0 / (2 * (m : ℝ) + 1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop
      (by norm_num))
  -- eventually `x ≤ 1/2` and `c0/(2m+1) ≤ 1/2`
  have hev1 : ∀ᶠ m in atTop, x m ≤ 1 / 2 := hx0.eventually (ge_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ m : ℕ in atTop, c0 / (2 * (m : ℝ) + 1) ≤ 1 / 2 :=
    hcN.eventually (ge_mem_nhds (by norm_num))
  have hev3 : ∀ᶠ m in atTop, 1 ≤ m := eventually_ge_atTop 1
  -- `x/2 ≤ |J| ≤ x(1 + c0)`
  have hJlow : ∀ m : ℕ, c0 / (2 * (m : ℝ) + 1) ≤ 1 / 2 → x m / 2 ≤ |besselJ (2 * m) z| := by
    intro m hm
    have h := hJ m
    have := abs_sub_abs_le_abs_sub (x m) (besselJ (2 * m) z)
    rw [abs_sub_comm] at h
    rw [abs_of_pos (hxpos m)] at this
    nlinarith [hxpos m]
  have hJup : ∀ m, |besselJ (2 * m) z| ≤ x m * (1 + c0) := by
    intro m
    have h := hJ m
    have h1 : c0 / (2 * (m : ℝ) + 1) ≤ c0 := div_le_self hc0pos.le (by
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith)
    have := abs_sub_abs_le_abs_sub (besselJ (2 * m) z) (x m)
    rw [abs_of_pos (hxpos m)] at this
    nlinarith [hxpos m]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the sup
    unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    have hev4 : ∀ᶠ m in atTop, x m ≤ c / 8 := hx0.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hev1, hev2, hev3, hev4] with m h1 h2 h3 h4
    have hN : 2 ≤ 2 * m := by omega
    have hNe : Even (2 * m) := even_two_mul m
    have hx1 : (|z| / 2) ^ (2 * m) / ((2 * m) ! : ℝ) < 1 := by
      have : x m < 1 := by linarith
      simpa [hxdef] using this
    have hT := abs_ringError_sub_first hN hNe z
    set J := besselJ (2 * m) z
    set T := 2 * x m ^ 2 / (1 - x m) with hT'
    have hTle : T ≤ 4 * x m ^ 2 := by
      rw [hT', div_le_iff₀ (by linarith)]
      nlinarith [hxpos m]
    have hup : ∀ φ₀, |ringError (2 * m) z φ₀| ≤ 2 * |J| + T := by
      intro φ₀
      have h := hT φ₀ hx1
      have hcos := Real.abs_cos_le_one (((2 * m : ℕ) : ℝ) * φ₀)
      have ha : |-2 * ((-1 : ℝ) ^ (2 * m / 2) * J * Real.cos (((2 * m : ℕ) : ℝ) * φ₀))| ≤
          2 * |J| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
        nlinarith [abs_nonneg J, abs_nonneg (Real.cos (((2 * m : ℕ) : ℝ) * φ₀))]
      have := abs_sub_abs_le_abs_sub (ringError (2 * m) z φ₀)
        (-2 * ((-1 : ℝ) ^ (2 * m / 2) * J * Real.cos (((2 * m : ℕ) : ℝ) * φ₀)))
      linarith
    have hlow : 2 * |J| - T ≤ |ringError (2 * m) z 0| := by
      have h := hT 0 hx1
      simp only [mul_zero, Real.cos_zero, mul_one] at h
      have ha : |-2 * ((-1 : ℝ) ^ (2 * m / 2) * J)| = 2 * |J| := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_two]
      have := abs_sub_abs_le_abs_sub (-2 * ((-1 : ℝ) ^ (2 * m / 2) * J))
        (ringError (2 * m) z 0)
      rw [abs_sub_comm] at h
      linarith
    have hbdd : BddAbove (Set.range fun φ₀ : ℝ => |ringError (2 * m) z φ₀|) :=
      ⟨2, by rintro _ ⟨φ₀, rfl⟩; exact abs_ringError_le_two hN z φ₀⟩
    have hsup1 : (⨆ φ₀ : ℝ, |ringError (2 * m) z φ₀|) ≤ 2 * |J| + T := ciSup_le hup
    have hsup2 : |ringError (2 * m) z 0| ≤ ⨆ φ₀ : ℝ, |ringError (2 * m) z φ₀| :=
      le_ciSup hbdd 0
    have hJl := hJlow m h2
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * |J|), abs_le]
    have hxm := hxpos m
    constructor <;> nlinarith
  · -- the leading term
    unfold IsEquivalent
    rw [isLittleO_iff]
    intro c hc
    have hev4 : ∀ᶠ m : ℕ in atTop, c0 / (2 * (m : ℝ) + 1) ≤ c :=
      hcN.eventually (ge_mem_nhds hc)
    filter_upwards [hev4] with m h4
    simp only [Pi.sub_apply, Real.norm_eq_abs]
    rw [show 2 * (z / 2) ^ (2 * m) / ((2 * m) ! : ℝ) = 2 * x m by rw [mul_div_assoc, hlead m]]
    rw [abs_of_pos (by linarith [hxpos m] : (0 : ℝ) < 2 * x m)]
    have h := hJ m
    have := abs_abs_sub_abs_le_abs_sub (besselJ (2 * m) z) (x m)
    rw [abs_of_pos (hxpos m)] at this
    rw [show 2 * |besselJ (2 * m) z| - 2 * x m = 2 * (|besselJ (2 * m) z| - x m) by ring,
      abs_mul, abs_two]
    have hxm := hxpos m
    nlinarith
  · -- faster than every power
    intro k
    rw [isLittleO_iff]
    intro c hc
    have hpk : Tendsto (fun N : ℕ => (N : ℝ) ^ k * (1 / 2 : ℝ) ^ N) atTop (𝓝 0) :=
      tendsto_pow_const_mul_const_pow_of_abs_lt_one k (by norm_num [abs_of_pos])
    have hfz := FloorSemiring.tendsto_pow_div_factorial_atTop (|z|)
    have hprod : Tendsto (fun m : ℕ => x m * ((2 * m : ℕ) : ℝ) ^ k) atTop (𝓝 0) := by
      have := (hpk.mul hfz).comp h2m
      rw [mul_zero] at this
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, hxdef, div_pow]
      ring
    have hev4 : ∀ᶠ m in atTop, x m * ((2 * m : ℕ) : ℝ) ^ k ≤ c / (2 * (1 + c0)) :=
      hprod.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hev3, hev4] with m h3 h4
    have hm : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * m by omega)
    have hpk0 : 0 < ((2 * m : ℕ) : ℝ) ^ k := by positivity
    have hnorm1 : ‖2 * |besselJ (2 * m) z|‖ = 2 * |besselJ (2 * m) z| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm2 : ‖(((2 * m : ℕ) : ℝ)⁻¹) ^ k‖ = (((2 * m : ℕ) : ℝ) ^ k)⁻¹ := by
      rw [Real.norm_eq_abs, inv_pow, abs_of_pos (inv_pos.2 hpk0)]
    rw [hnorm1, hnorm2, ← div_eq_mul_inv, le_div_iff₀ hpk0]
    rw [le_div_iff₀ (by positivity)] at h4
    have := hJup m
    have hxm := hxpos m
    nlinarith [mul_le_mul_of_nonneg_right this hpk0.le]
  · -- faster than every geometric rate
    intro r hr
    rw [isLittleO_iff]
    intro c hc
    have hq : Tendsto (fun m : ℕ => x m / r ^ (2 * m)) atTop (𝓝 0) := by
      have := (FloorSemiring.tendsto_pow_div_factorial_atTop (|z| / 2 / r)).comp h2m
      refine this.congr fun m => ?_
      simp only [Function.comp_apply, hxdef, div_pow]
      field_simp
    have hev4 : ∀ᶠ m in atTop, x m / r ^ (2 * m) ≤ c / (2 * (1 + c0)) :=
      hq.eventually (ge_mem_nhds (by positivity))
    filter_upwards [hev4] with m h4
    have hrm : 0 < r ^ (2 * m) := by positivity
    have hnorm1 : ‖2 * |besselJ (2 * m) z|‖ = 2 * |besselJ (2 * m) z| := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hnorm2 : ‖r ^ (2 * m)‖ = r ^ (2 * m) := by rw [Real.norm_eq_abs, abs_of_pos hrm]
    rw [hnorm1, hnorm2]
    rw [div_le_iff₀ hrm] at h4
    have := hJup m
    have hxm := hxpos m
    have key : 2 * (1 + c0) * (c / (2 * (1 + c0))) = c := by field_simp
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (1 + c0))
    nlinarith

end Pyramids
