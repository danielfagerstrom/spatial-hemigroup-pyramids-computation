/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.RingQuadrature

/-!
# `cor:ring-cascade-error`: the ring's error over a cascade

Blueprint: `blueprint/src/parts/07-computation.tex`, `cor:ring-cascade-error`. Phase 5, wave 1f.

`0 ≤ P_N(z, φ₀) ≤ z²/2` (`ringExponent_bounds`), so `∑ᵢ ℓP_N(z_i, φ₀)` converges against a
geometric series in `q^{-2}`. The pointwise bound of `prop:ring-quadrature`(2), at `R = z_i`, gives
`|E_N(z_i, φ₀)| ≤ 4(eτ|ω|/2N)^N q^{-iN}`, so `∑ᵢ E_N(z_i, φ₀)` converges, and with it
`∑ᵢ ℓ(1 - J_0(z_i))`, the difference of the two. Each product is the exponential of minus its sum
(Mathlib's `HasSum.rexp`). Both sums are nonnegative (`|J_0| ≤ 1`), and
`|e^{-A} - e^{-B}| ≤ |A - B|` for `A, B ≥ 0` (`abs_exp_neg_sub_le`) gives the bound after summing
the geometric series.
-/

namespace Pyramids

/-- `|e^{-A} - e^{-B}| ≤ |A - B|` for `A, B ≥ 0`. -/
theorem abs_exp_neg_sub_le {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    |Real.exp (-A) - Real.exp (-B)| ≤ |A - B| := by
  wlog h : A ≤ B generalizing A B
  · rw [abs_sub_comm, abs_sub_comm A]; exact this hB hA (le_of_not_ge h)
  have e : Real.exp (-B) = Real.exp (-A) * Real.exp (-(B - A)) := by
    rw [← Real.exp_add]; ring_nf
  have h1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 : 0 < Real.exp (-A) := Real.exp_pos _
  have h3 : Real.exp (-(B - A)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h4 := Real.add_one_le_exp (-(B - A))
  rw [e, abs_of_nonneg (by nlinarith), abs_of_nonpos (by linarith)]
  nlinarith

/-- `0 ≤ P_N(z, φ₀) ≤ z²/2`: `P_N` is a mean of `1 - cos`, and `1 - cos y ≤ y²/2`. -/
theorem ringExponent_bounds {N : ℕ} (hN : N ≠ 0) (z φ₀ : ℝ) :
    0 ≤ ringExponent N z φ₀ ∧ ringExponent N z φ₀ ≤ z ^ 2 / 2 := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have e : ringExponent N z φ₀ = (N : ℝ)⁻¹ *
      ∑ j ∈ Finset.range N, (1 - Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N))) := by
    rw [ringExponent, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, mul_sub, inv_mul_cancel₀ hNR.ne']
  have hterm : ∀ j ∈ Finset.range N,
      0 ≤ 1 - Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N)) ∧
        1 - Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N)) ≤ z ^ 2 / 2 := by
    intro j _
    set c := Real.cos (φ₀ + 2 * Real.pi * j / N)
    have hc : c ^ 2 ≤ 1 := by
      have := Real.abs_cos_le_one (φ₀ + 2 * Real.pi * j / N)
      nlinarith [abs_nonneg c, sq_abs c]
    have h1 := Real.one_sub_sq_div_two_le_cos (x := z * c)
    refine ⟨by linarith [Real.cos_le_one (z * c)], ?_⟩
    have : (z * c) ^ 2 ≤ z ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg z]
    linarith
  rw [e]
  refine ⟨mul_nonneg (inv_nonneg.2 hNR.le) (Finset.sum_nonneg fun j hj => (hterm j hj).1), ?_⟩
  have hs := Finset.sum_le_card_nsmul _ _ _ fun j hj => (hterm j hj).2
  rw [Finset.card_range, nsmul_eq_mul] at hs
  calc (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, (1 - Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N)))
      ≤ (N : ℝ)⁻¹ * (N * (z ^ 2 / 2)) := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hNR.le)
    _ = z ^ 2 / 2 := by rw [← mul_assoc, inv_mul_cancel₀ hNR.ne', one_mul]

/-- **`cor:ring-cascade-error`.** For an integer `q ≥ 2`, `ℓ = log q`, `τ > 0`, even `N ≥ 2`,
`ψ₀ ∈ ℝ` and `ω ∈ ℝ² ∖ {0}`, with `z_i := τq^{-i}|ω|` and `φ₀ := ψ₀ - arg ω`: if `N ≥ eτ|ω|`, the
products `∏_{i ≥ 0} e^{-ℓP_N(z_i, φ₀)}` and `∏_{i ≥ 0} e^{-ℓ(1 - J_0(z_i))}` converge, and their
difference is at most `4ℓ/(1 - q^{-N}) · (eτ|ω|/2N)^N`. -/
theorem ring_cascade_error {q : ℕ} (hq : 2 ≤ q) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 2 ≤ N)
    (hNe : Even N) (ψ₀ : ℝ) {ω : Fin 2 → ℝ} (hω : ω ≠ 0)
    (hNω : Real.exp 1 * τ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) ≤ N) :
    ∃ P₁ P₂ : ℝ,
      HasProd (fun i : ℕ => Real.exp (-(Real.log q *
        ringExponent N (τ * ((q : ℝ) ^ i)⁻¹ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2))
          (ψ₀ - Complex.arg ⟨ω 0, ω 1⟩)))) P₁ ∧
      HasProd (fun i : ℕ => Real.exp (-(Real.log q *
        (1 - besselJ 0 (τ * ((q : ℝ) ^ i)⁻¹ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2)))))) P₂ ∧
      |P₁ - P₂| ≤ 4 * Real.log q / (1 - ((q : ℝ) ^ N)⁻¹) *
        (Real.exp 1 * τ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) / (2 * N)) ^ N := by
  set R := Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) with hRdef
  set φ := ψ₀ - Complex.arg ⟨ω 0, ω 1⟩
  set ℓ := Real.log q with hℓ
  have hqR : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  have hℓ0 : 0 < ℓ := Real.log_pos hqR
  have hN0 : N ≠ 0 := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hR : 0 < R := by
    refine Real.sqrt_pos.2 ?_
    by_contra hc
    apply hω
    have h0 : ω 0 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
    have h1 : ω 1 = 0 := by nlinarith [sq_nonneg (ω 0), sq_nonneg (ω 1)]
    funext i
    fin_cases i <;> simp [h0, h1]
  set z : ℕ → ℝ := fun i => τ * ((q : ℝ) ^ i)⁻¹ * R with hz
  have hzpos : ∀ i, 0 < z i := fun i => by simp only [hz]; positivity
  have hzle : ∀ i, z i ≤ τ * R := fun i => by
    simp only [hz]
    have : ((q : ℝ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hqR.le)
    have : τ * ((q : ℝ) ^ i)⁻¹ * R ≤ τ * 1 * R := by gcongr
    linarith
  set c := Real.exp 1 * τ * R / (2 * N) with hc
  set r := ((q : ℝ) ^ N)⁻¹ with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hqR hN0)
  -- the error at level `i`
  have hE : ∀ i, |ringError N (z i) φ| ≤ 4 * c ^ N * r ^ i := by
    intro i
    have hb := (ring_quadrature_2 hN hNe).2.2 (z i) (hzpos i)
      ((mul_le_mul_of_nonneg_left (hzle i) (Real.exp_pos 1).le).trans
        (by rw [← mul_assoc]; exact hNω)) (z i) φ (le_of_eq (abs_of_pos (hzpos i)))
    have e : Real.exp 1 * z i / (2 * N) = c * ((q : ℝ) ^ i)⁻¹ := by
      simp only [hz, hc]; ring
    have e2 : (c * ((q : ℝ) ^ i)⁻¹) ^ N = c ^ N * r ^ i := by
      rw [mul_pow, hr, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm i N]
    rw [e, e2] at hb
    linarith
  -- the exponents
  set a : ℕ → ℝ := fun i => ℓ * ringExponent N (z i) φ with ha
  set b : ℕ → ℝ := fun i => ℓ * (1 - besselJ 0 (z i)) with hb
  have ha0 : ∀ i, 0 ≤ a i := fun i =>
    mul_nonneg hℓ0.le (ringExponent_bounds hN0 (z i) φ).1
  have hb0 : ∀ i, 0 ≤ b i := fun i => by
    have := abs_besselJ_le 0 (z i)
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at this
    exact mul_nonneg hℓ0.le (by linarith [(abs_le.1 this).2])
  have hab : ∀ i, a i - b i = ℓ * ringError N (z i) φ := fun i => by
    simp only [ha, hb, ringError]; ring
  -- summability
  have hq2 : ((q : ℝ) ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hqR (by norm_num))
  have hsa : Summable a := by
    refine Summable.of_nonneg_of_le ha0 (fun i => ?_)
      ((summable_geometric_of_lt_one (by positivity) hq2).mul_left (ℓ * (τ * R) ^ 2 / 2))
    have hle := (ringExponent_bounds hN0 (z i) φ).2
    have ez : z i ^ 2 = (τ * R) ^ 2 * (((q : ℝ) ^ 2)⁻¹) ^ i := by
      simp only [hz]
      rw [inv_pow, ← pow_mul, mul_comm 2 i, pow_mul]
      field_simp
    calc a i ≤ ℓ * (z i ^ 2 / 2) := mul_le_mul_of_nonneg_left hle hℓ0.le
      _ = ℓ * (τ * R) ^ 2 / 2 * (((q : ℝ) ^ 2)⁻¹) ^ i := by rw [ez]; ring
  have hgeo : Summable fun i : ℕ => 4 * c ^ N * r ^ i :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  have hsE : Summable fun i => ringError N (z i) φ :=
    Summable.of_norm_bounded hgeo fun i => by rw [Real.norm_eq_abs]; exact hE i
  have hsb : Summable b := by
    have := hsa.sub (hsE.mul_left ℓ)
    refine this.congr fun i => ?_
    have := hab i
    linarith
  refine ⟨Real.exp (-∑' i, a i), Real.exp (-∑' i, b i), hsa.hasSum.neg.rexp,
    hsb.hasSum.neg.rexp, ?_⟩
  refine (abs_exp_neg_sub_le (tsum_nonneg ha0) (tsum_nonneg hb0)).trans ?_
  rw [← hsa.tsum_sub hsb]
  simp_rw [hab]
  rw [tsum_mul_left, abs_mul, abs_of_pos hℓ0]
  have h1 : |∑' i, ringError N (z i) φ| ≤ ∑' i : ℕ, 4 * c ^ N * r ^ i := by
    have hn := norm_tsum_le_tsum_norm hsE.norm
    simp only [Real.norm_eq_abs] at hn
    refine hn.trans ?_
    exact Summable.tsum_le_tsum (fun i => hE i) hsE.abs hgeo
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at h1
  calc ℓ * |∑' i, ringError N (z i) φ| ≤ ℓ * (4 * c ^ N * (1 - r)⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hℓ0.le
    _ = 4 * ℓ / (1 - r) * c ^ N := by ring

end Pyramids
