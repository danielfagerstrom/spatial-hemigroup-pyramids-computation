/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.SubsamplingSup

/-!
# `prop:subsampling-discrepancy`: the lower bounds

Blueprint: `blueprint/src/parts/07-computation.tex`, `prop:subsampling-discrepancy`, clause (2)
and the lower bound of clause (4). Phase 5, wave 3b. The route is described in
`Computation/SubsamplingSup.lean`.
-/

namespace Pyramids

open MeasureTheory Set Filter Asymptotics

open scoped Topology ENNReal

/-! ## The bounds on `g` -/

theorem gcos_le_sq (x : ℝ) : gcos x ≤ x ^ 2 := by linarith [(cosine_bounds x).1.1]

theorem gcos_ge_quartic (x : ℝ) : x ^ 2 - x ^ 4 / 12 ≤ gcos x := by
  linarith [(cosine_bounds x).1.2]

theorem gcos_le_sextic (x : ℝ) : gcos x ≤ x ^ 2 - x ^ 4 / 12 + x ^ 6 / 360 := by
  linarith [(cosine_bounds x).2.1.2]

/-! ## The transfer `ρ²/(ρ² + cG)` against its ideal form `1/(1 + cw²)` -/

theorem frac_ge_ideal {ρ w c G : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hG0 : 0 ≤ G)
    (hG : G ≤ ρ ^ 2 * w ^ 2) : 1 / (1 + c * w ^ 2) ≤ ρ ^ 2 / (ρ ^ 2 + c * G) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hG hc.le]

theorem frac_sub_ideal {ρ w c G : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hG0 : 0 ≤ G) :
    ρ ^ 2 / (ρ ^ 2 + c * G) - 1 / (1 + c * w ^ 2) =
      c * (ρ ^ 2 * w ^ 2 - G) / ((ρ ^ 2 + c * G) * (1 + c * w ^ 2)) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have h1 : 0 < ρ ^ 2 + c * G := by positivity
  have h2 : 0 < 1 + c * w ^ 2 := by positivity
  field_simp
  ring

theorem frac_le_ideal {ρ w c G : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hG0 : 0 ≤ G)
    (hGlo : ρ ^ 2 * w ^ 2 - ρ ^ 4 * w ^ 4 / 12 ≤ G) :
    ρ ^ 2 / (ρ ^ 2 + c * G) ≤ 1 / (1 + c * w ^ 2) + ρ ^ 2 * (c * w ^ 4 / 12) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have e := frac_sub_ideal (w := w) hρ hc hG0
  have hden : ρ ^ 2 ≤ (ρ ^ 2 + c * G) * (1 + c * w ^ 2) := by
    have h1 : ρ ^ 2 ≤ ρ ^ 2 + c * G := by nlinarith [mul_nonneg hc.le hG0]
    have h2 : (1 : ℝ) ≤ 1 + c * w ^ 2 := by nlinarith [mul_nonneg hc.le (sq_nonneg w)]
    nlinarith [mul_nonneg hc.le hG0]
  have hnum : c * (ρ ^ 2 * w ^ 2 - G) ≤ c * (ρ ^ 4 * w ^ 4 / 12) :=
    mul_le_mul_of_nonneg_left (by linarith) hc.le
  have h3 : c * (ρ ^ 2 * w ^ 2 - G) / ((ρ ^ 2 + c * G) * (1 + c * w ^ 2)) ≤
      c * (ρ ^ 4 * w ^ 4 / 12) / ρ ^ 2 :=
    div_le_div₀ (by positivity) hnum hρ2 hden
  have e2 : c * (ρ ^ 4 * w ^ 4 / 12) / ρ ^ 2 = ρ ^ 2 * (c * w ^ 4 / 12) := by field_simp
  linarith

theorem frac_ge_refined {ρ w c G : ℝ} (hρ : 0 < ρ) (hc : 0 < c) (hG0 : 0 ≤ G)
    (hG : G ≤ ρ ^ 2 * w ^ 2)
    (hGhi : G ≤ ρ ^ 2 * w ^ 2 - ρ ^ 4 * w ^ 4 / 12 + ρ ^ 6 * w ^ 6 / 360) :
    1 / (1 + c * w ^ 2) + ρ ^ 2 * (c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2)) -
      ρ ^ 4 * (c * w ^ 6 / 360) ≤ ρ ^ 2 / (ρ ^ 2 + c * G) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have e := frac_sub_ideal (w := w) hρ hc hG0
  have hA : (1 : ℝ) ≤ 1 + c * w ^ 2 := by nlinarith [mul_nonneg hc.le (sq_nonneg w)]
  have hden : (ρ ^ 2 + c * G) * (1 + c * w ^ 2) ≤ ρ ^ 2 * (1 + c * w ^ 2) ^ 2 := by
    have : ρ ^ 2 + c * G ≤ ρ ^ 2 * (1 + c * w ^ 2) := by
      nlinarith [mul_le_mul_of_nonneg_left hG hc.le]
    calc _ ≤ ρ ^ 2 * (1 + c * w ^ 2) * (1 + c * w ^ 2) :=
          mul_le_mul_of_nonneg_right this (by linarith)
      _ = _ := by ring
  have h1 : c * (ρ ^ 2 * w ^ 2 - G) / (ρ ^ 2 * (1 + c * w ^ 2) ^ 2) ≤
      c * (ρ ^ 2 * w ^ 2 - G) / ((ρ ^ 2 + c * G) * (1 + c * w ^ 2)) :=
    div_le_div_of_nonneg_left (mul_nonneg hc.le (by linarith)) (by positivity) hden
  have h2 : c * (ρ ^ 4 * w ^ 4 / 12 - ρ ^ 6 * w ^ 6 / 360) / (ρ ^ 2 * (1 + c * w ^ 2) ^ 2) ≤
      c * (ρ ^ 2 * w ^ 2 - G) / (ρ ^ 2 * (1 + c * w ^ 2) ^ 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hc.le) (by positivity)
  have e2 : c * (ρ ^ 4 * w ^ 4 / 12 - ρ ^ 6 * w ^ 6 / 360) / (ρ ^ 2 * (1 + c * w ^ 2) ^ 2) =
      ρ ^ 2 * (c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2)) -
        ρ ^ 4 * (c * w ^ 6 / 360) / (1 + c * w ^ 2) ^ 2 := by
    field_simp
  have h3 : ρ ^ 4 * (c * w ^ 6 / 360) / (1 + c * w ^ 2) ^ 2 ≤ ρ ^ 4 * (c * w ^ 6 / 360) :=
    div_le_self (by positivity) (by nlinarith)
  linarith

/-- **The coarse member from above**, when its range is at most `ρ_q²(1 + ηρ²)`. -/
theorem coarse_le_ideal {x Q ρ η w c Gq : ℝ} (hx : 0 < x) (hQ : 0 < Q) (hρ : 0 < ρ)
    (hη : 0 ≤ η) (hc : 0 < c) (hxle : x ≤ Q * ρ ^ 2 * (1 + η * ρ ^ 2))
    (hτ : Q * ρ ^ 2 * w ^ 2 / 12 ≤ 1)
    (hGq : Q * ρ ^ 2 * w ^ 2 * (1 - Q * ρ ^ 2 * w ^ 2 / 12) ≤ Gq) :
    x / (x + c * Gq) ≤ 1 / (1 + c * w ^ 2) +
      ρ ^ 2 * (c * w ^ 2 * (η + Q * w ^ 2 / 12) / (1 + c * w ^ 2) ^ 2) +
      ρ ^ 4 * ((c * w ^ 2) ^ 2 * (η + Q * w ^ 2 / 12) * (Q * w ^ 2 / 12)) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set τ := Q * ρ ^ 2 * w ^ 2 / 12 with hτdef
  have hτ0 : 0 ≤ τ := by positivity
  set σ := c * w ^ 2 with hσ
  have hσ0 : 0 ≤ σ := by positivity
  set e := η * ρ ^ 2 with he
  have he0 : 0 ≤ e := by positivity
  have hG1 : 0 ≤ Q * ρ ^ 2 * w ^ 2 * (1 - τ) :=
    mul_nonneg (by positivity) (by linarith)
  have hGq0 : 0 ≤ Gq := hG1.trans hGq
  set xp := Q * ρ ^ 2 * (1 + e) with hxp
  have hxp0 : 0 < xp := by positivity
  -- monotone in the range
  have s1 : x / (x + c * Gq) ≤ xp / (xp + c * Gq) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hxle (mul_nonneg hc.le hGq0)]
  -- monotone in the symbol
  have s2 : xp / (xp + c * Gq) ≤ xp / (xp + c * (Q * ρ ^ 2 * w ^ 2 * (1 - τ))) :=
    div_le_div_of_nonneg_left hxp0.le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hGq hc.le])
  have s3 : xp / (xp + c * (Q * ρ ^ 2 * w ^ 2 * (1 - τ))) =
      (1 + e) / ((1 + e) + σ * (1 - τ)) := by
    have h1 : 0 < (1 + e) + σ * (1 - τ) := by
      have : 0 ≤ σ * (1 - τ) := mul_nonneg hσ0 (by linarith)
      linarith
    have h2 : xp + c * (Q * ρ ^ 2 * w ^ 2 * (1 - τ)) = Q * ρ ^ 2 * ((1 + e) + σ * (1 - τ)) := by
      rw [hxp, hσ]; ring
    rw [h2, hxp, mul_div_mul_left _ _ (by positivity)]
  have hB : 1 ≤ 1 + σ * (1 - τ) := by
    have : 0 ≤ σ * (1 - τ) := mul_nonneg hσ0 (by linarith)
    linarith
  have hA : 1 ≤ 1 + σ := by linarith
  have s4 : (1 + e) / ((1 + e) + σ * (1 - τ)) - 1 / (1 + σ) =
      σ * (e + τ) / (((1 + e) + σ * (1 - τ)) * (1 + σ)) := by
    have h1 : 0 < (1 + e) + σ * (1 - τ) := by linarith
    field_simp
    ring
  have s5 : σ * (e + τ) / (((1 + e) + σ * (1 - τ)) * (1 + σ)) ≤
      σ * (e + τ) / ((1 + σ * (1 - τ)) * (1 + σ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have s6 : σ * (e + τ) / ((1 + σ * (1 - τ)) * (1 + σ)) =
      σ * (e + τ) / (1 + σ) ^ 2 +
        σ * (e + τ) * (σ * τ) / ((1 + σ) ^ 2 * (1 + σ * (1 - τ))) := by
    have h1 : 0 < 1 + σ * (1 - τ) := by linarith
    field_simp
    ring
  have s7 : σ * (e + τ) * (σ * τ) / ((1 + σ) ^ 2 * (1 + σ * (1 - τ))) ≤
      σ * (e + τ) * (σ * τ) :=
    div_le_self (by positivity) (by nlinarith)
  have e1 : σ * (e + τ) / (1 + σ) ^ 2 = ρ ^ 2 * (σ * (η + Q * w ^ 2 / 12) / (1 + σ) ^ 2) := by
    rw [he, hτdef]; ring
  have e2 : σ * (e + τ) * (σ * τ) = ρ ^ 4 * (σ ^ 2 * (η + Q * w ^ 2 / 12) * (Q * w ^ 2 / 12)) := by
    rw [he, hτdef]; ring
  linarith

/-- **The renormalized transfer from below.** -/
theorem renorm_ge {m a a0 A K E : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (ha0 : 0 ≤ a0) (hE : 0 ≤ E)
    (ha : a0 - E ≤ a) (hK : 0 ≤ K) (hA1 : A - K ≤ a0) (hA2 : a0 ≤ A) :
    m + A * (1 - m) - (K + A ^ 2) - E ≤ (m + a) / (1 + a0) := by
  have h1 : m + a0 * (1 - m) - a0 ^ 2 - E ≤ (m + a) / (1 + a0) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg a0) hm0, pow_nonneg ha0 3, mul_nonneg ha0 hE]
  have h2 : A * (1 - m) - K - A ^ 2 ≤ a0 * (1 - m) - a0 ^ 2 := by
    have hm' : 0 ≤ 1 - m := by linarith
    have : (A - K) * (1 - m) ≤ a0 * (1 - m) := mul_le_mul_of_nonneg_right hA1 hm'
    have hK' : K * (1 - m) ≤ K := by nlinarith
    have hsq : a0 ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ ha0 hA2 2
    nlinarith
  linarith

/-- **The range of a member close to `S` at the first test point** is at most
`ρ_q²(1 + ηρ²)`. -/
theorem range_le_of_close {x c Q ρ B Gq : ℝ} (hx : 0 < x) (hc : 0 < c) (hQ : 0 < Q)
    (hρ : 0 < ρ) (hB : 0 ≤ B) (hGq0 : 0 ≤ Gq) (hGq : Gq ≤ Q * ρ ^ 2)
    (hk : x / (x + c * Gq) ≤ 1 / (1 + c) + B * ρ ^ 2)
    (hsmall : B * ρ ^ 2 ≤ c / (2 * (1 + c))) :
    x ≤ Q * ρ ^ 2 * (1 + 2 * (1 + c) ^ 2 * B / c * ρ ^ 2) := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  set β := B * ρ ^ 2 with hβ
  have hβ0 : 0 ≤ β := by positivity
  set k := 1 / (1 + c) + β with hkdef
  have h1 : x / (x + c * (Q * ρ ^ 2)) ≤ k :=
    le_trans (div_le_div_of_nonneg_left hx.le (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hGq hc.le])) hk
  rw [div_le_iff₀ (by positivity)] at h1
  have hk1 : c / (2 * (1 + c)) ≤ 1 - k := by
    have : 1 - 1 / (1 + c) = c / (1 + c) := by field_simp; ring
    have e2 : c / (1 + c) = 2 * (c / (2 * (1 + c))) := by field_simp
    rw [hkdef]; linarith
  have hkpos : 0 < 1 - k := lt_of_lt_of_le (by positivity) hk1
  have hkc : k * c = (1 - k) + (1 + c) * β := by
    rw [hkdef]; field_simp; ring
  have hη : (1 + c) * β ≤ (1 - k) * (2 * (1 + c) ^ 2 * B / c * ρ ^ 2) := by
    have e : 2 * (1 + c) ^ 2 * B / c * ρ ^ 2 = 2 * (1 + c) ^ 2 / c * β := by rw [hβ]; ring
    rw [e]
    have h3 : c / (2 * (1 + c)) * (2 * (1 + c) ^ 2 / c * β) ≤
        (1 - k) * (2 * (1 + c) ^ 2 / c * β) :=
      mul_le_mul_of_nonneg_right hk1 (by positivity)
    have e3 : c / (2 * (1 + c)) * (2 * (1 + c) ^ 2 / c * β) = (1 + c) * β := by field_simp
    linarith
  have h4 : (1 - k) * x ≤ (1 - k) * (Q * ρ ^ 2 * (1 + 2 * (1 + c) ^ 2 * B / c * ρ ^ 2)) := by
    have : (1 - k) * x ≤ k * c * (Q * ρ ^ 2) := by nlinarith
    have h5 : k * c * (Q * ρ ^ 2) ≤
        ((1 - k) + (1 - k) * (2 * (1 + c) ^ 2 * B / c * ρ ^ 2)) * (Q * ρ ^ 2) := by
      rw [hkc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    nlinarith
  exact le_of_mul_le_mul_left h4 hkpos

/-! ## Clause (2), index `1` -/

theorem testPt_mem_of_le_one (s : PlaneStencil) {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1) :
    testPt s z ∈ phaseBox :=
  testPt_mem_phaseBox s (by rw [abs_of_nonneg hz0]; linarith [Real.pi_gt_three])

/-- The bracket of the `ρ²` term at the test point `w`. -/
theorem bracket_ge {c w Y0 Q η ε ξ : ℝ} (hc : 1 ≤ c) (hw : 1 ≤ w) (hQ : 1 ≤ Q) (hη : 0 ≤ η)
    (hε : 0 ≤ ε) (hξ : ξ = Y0 - (Q - 1) / (12 * c)) (hwε : Y0 + η ≤ ε * w / 2) :
    ξ - ε / 2 ≤ c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2) + Y0 * (1 - 1 / (1 + c * w ^ 2)) -
      c * w ^ 2 * (η + Q * w ^ 2 / 12) / (1 + c * w ^ 2) ^ 2 := by
  have hc0 : 0 < c := by linarith
  have hσ : 0 < 1 + c * w ^ 2 := by positivity
  set P := (Q - 1) / (12 * c) with hP
  have hP0 : 0 ≤ P := div_nonneg (by linarith) (by positivity)
  set v := 1 / (1 + c * w ^ 2) with hv
  have hv0 : 0 ≤ v := by positivity
  have hv1 : v * (1 + c * w ^ 2) = 1 := by rw [hv]; field_simp
  have hvle : v ≤ 1 := by rw [hv, div_le_one hσ]; nlinarith [sq_nonneg w]
  have hvw : v * w ≤ 1 := by
    have : w ≤ 1 + c * w ^ 2 := by nlinarith
    calc v * w ≤ v * (1 + c * w ^ 2) := mul_le_mul_of_nonneg_left this hv0
      _ = 1 := hv1
  have e : c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2) + Y0 * (1 - v) -
      c * w ^ 2 * (η + Q * w ^ 2 / 12) / (1 + c * w ^ 2) ^ 2 =
      Y0 * (1 - v) - P * (1 - v) ^ 2 - η * (1 - v) * v := by
    rw [hv, hP]; field_simp; ring
  rw [e]
  have h1 : P * (1 - v) ^ 2 ≤ P * (1 - v) :=
    mul_le_mul_of_nonneg_left (by nlinarith) hP0
  have h2 : η * (1 - v) * v ≤ η * v := by nlinarith [mul_nonneg hη hv0]
  have h3 : (Y0 + η) * v ≤ ε / 2 := by
    calc (Y0 + η) * v ≤ ε * w / 2 * v := mul_le_mul_of_nonneg_right hwε hv0
      _ = ε / 2 * (v * w) := by ring
      _ ≤ ε / 2 * 1 := mul_le_mul_of_nonneg_left hvw (by linarith)
      _ = ε / 2 := mul_one _
  have h4 : 0 ≤ P * v := mul_nonneg hP0 hv0
  nlinarith

/-- **`Ŝ` from below at the test point `ρ_q w e`.** -/
theorem subsSRe_testPt_ge (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {w : ℝ} (hw : 0 ≤ w) (hρw : q * (h / t * w) ≤ 1) :
    1 / (1 + testC s * w ^ 2) +
        (h / t) ^ 2 * (testC s * w ^ 4 / (12 * (1 + testC s * w ^ 2) ^ 2) +
          subsY0 s h q * (1 - 1 / (1 + testC s * w ^ 2))) -
        (h / t) ^ 4 * (testC s * w ^ 6 / 360 + subsY0 s h q * (testC s * w ^ 4 / 12) +
          (q : ℝ) ^ 2 / aliasC q ^ 2 + subsY0 s h q ^ 2 +
          aliasIncC q * testC s * (q : ℝ) ^ 2 * w ^ 2) ≤
      subsSRe s h t q 1 (testPt s (q * (h / t * w))) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq0
  set c := testC s with hc
  have hc0 : 0 < c := testC_pos s
  set ρ := h / t with hρ
  have hρ0 : 0 < ρ := div_pos hh ht
  set Y0 := subsY0 s h q with hY0def
  have hY0 : 0 ≤ Y0 := le_trans (div_nonneg (by nlinarith) (by norm_num)) (subsY0_ge s hh hq0)
  have hz0 : 0 ≤ q * (ρ * w) := by positivity
  have hmem : testPt s (q * (ρ * w)) ∈ phaseBox :=
    testPt_mem_phaseBox s (by rw [abs_of_nonneg hz0]; linarith [Real.pi_gt_three])
  set G := gcos (ρ * w) with hG
  have hG0 : 0 ≤ G := gcos_nonneg _
  have hG1 : G ≤ ρ ^ 2 * w ^ 2 := by
    have := gcos_le_sq (ρ * w); rw [mul_pow] at this; exact this
  have hG2 : G ≤ ρ ^ 2 * w ^ 2 - ρ ^ 4 * w ^ 4 / 12 + ρ ^ 6 * w ^ 6 / 360 := by
    have := gcos_le_sextic (ρ * w); simp only [mul_pow] at this; exact this
  have hG3 : ρ ^ 2 * w ^ 2 - ρ ^ 4 * w ^ 4 / 12 ≤ G := by
    have := gcos_ge_quartic (ρ * w); simp only [mul_pow] at this; exact this
  have lo := frac_ge_refined hρ0 hc0 hG0 hG1 hG2
  have hi := frac_le_ideal hρ0 hc0 hG0 hG3
  set m := ρ ^ 2 / (ρ ^ 2 + c * G) with hm
  have hm0 : 0 ≤ m := by positivity
  have hm1 : m ≤ 1 := by
    rw [hm, div_le_one (by positivity)]; nlinarith [mul_nonneg hc0.le hG0]
  have hSdef : subsSRe s h t q 1 (testPt s (q * (ρ * w))) =
      (m + aliasSum s h t q 1 (testPt s (q * (ρ * w)))) / (1 + aliasSum s h t q 1 0) := by
    rw [subsSRe, pow_one, smul_testPt, inv_mul_cancel_left₀ hqR.ne', subsTransfer_eq,
      subsTildeD_testPt s hh.ne']
  have hinc := aliasSum_one_sub_le s hh ht hq hmem
  rw [testPt_normSq] at hinc
  have hale := aliasSum_one_zero_le s hh ht hq0
  have hage := aliasSum_one_zero_ge s hh ht hq0
  rw [← hρ, ← hc] at hinc
  rw [← hρ, ← hY0def] at hale hage
  set a := aliasSum s h t q 1 (testPt s (q * (ρ * w)))
  set a0 := aliasSum s h t q 1 0
  have ha0 : 0 ≤ a0 := aliasSum_nonneg s hh ht q 1 0
  have hE : 0 ≤ ρ ^ 2 * aliasIncC q * (c * (q * (ρ * w)) ^ 2) := by
    have := aliasIncC_nonneg hq0
    positivity
  have hK : 0 ≤ ρ ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) := by positivity
  have haE : a0 - ρ ^ 2 * aliasIncC q * (c * (q * (ρ * w)) ^ 2) ≤ a := by
    linarith [(abs_le.1 hinc).1]
  have key := renorm_ge (A := ρ ^ 2 * Y0) hm0 hm1 ha0 hE haE hK hage hale
  rw [hSdef]
  refine le_trans ?_ key
  have hA : 0 ≤ ρ ^ 2 * Y0 := by positivity
  have hprod := mul_le_mul_of_nonneg_left hi hA
  set i := 1 / (1 + c * w ^ 2)
  set α := c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2)
  set K := (q : ℝ) ^ 2 / aliasC q ^ 2
  nlinarith [hprod, lo]

/-- **Clause (2), index `1`**: every member of index `1` is at distance at least
`(ξ_q - ε)ρ²` from `S` at one of two test points, for `ρ ≤ ρ₀(ε)`. -/
theorem index_one_lower (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ t : ℝ, 0 < t → h / t ≤ ρ₀ → ∀ x : ℝ, 0 < x → ∃ Θ ∈ phaseBox,
      (subsFloor s h q - ε) * (h / t) ^ 2 ≤
        |subsSRe s h t q 1 Θ - x / (x + subsTildeD s h Θ)| := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨c, hc⟩ : ∃ c, c = testC s := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ testC_pos s
  have hc1 : 1 ≤ c := hc ▸ one_le_testC s
  have hQ4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
  obtain ⟨Y0, hY0def⟩ : ∃ Y0, Y0 = subsY0 s h q := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y0 :=
    hY0def ▸ le_trans (div_nonneg (by linarith) (by norm_num)) (subsY0_ge s hh hq0)
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = subsFloor s h q := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := hξ ▸ subsFloor_pos s hh hq
  have hξY : ξ = Y0 - ((q : ℝ) ^ 2 - 1) / (12 * c) := by rw [hξ, hY0def, hc, subsFloor_eq]
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (subsYq s h q).toReal := ⟨_, rfl⟩
  have hY : 0 ≤ Y := hYdef ▸ ENNReal.toReal_nonneg
  obtain ⟨B, hB⟩ : ∃ B, B = Y + ξ + c / 12 := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = 2 * (1 + c) ^ 2 * B / c := ⟨_, rfl⟩
  have hη0 : 0 ≤ η := by rw [hη]; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = 1 + 2 * (Y0 + η) / ε := ⟨_, rfl⟩
  have hw1 : 1 ≤ w := by
    have : 0 ≤ 2 * (Y0 + η) / ε := by positivity
    linarith
  have hwε : Y0 + η ≤ ε * w / 2 := by
    have e : ε * w / 2 = ε / 2 + (Y0 + η) := by rw [hw]; field_simp
    linarith
  have hIC := aliasIncC_nonneg hq0
  have hAC := aliasC_pos (q := q) hq0
  have hw0 : 0 < w := by linarith
  obtain ⟨CS, hCS⟩ : ∃ CS, CS = c * w ^ 6 / 360 + Y0 * (c * w ^ 4 / 12) +
    (q : ℝ) ^ 2 / aliasC q ^ 2 + Y0 ^ 2 + aliasIncC q * c * (q : ℝ) ^ 2 * w ^ 2 := ⟨_, rfl⟩
  obtain ⟨Cκ, hCκ⟩ : ∃ Cκ, Cκ = (c * w ^ 2) ^ 2 * (η + (q : ℝ) ^ 2 * w ^ 2 / 12) *
    ((q : ℝ) ^ 2 * w ^ 2 / 12) := ⟨_, rfl⟩
  have hCS0 : 0 < CS := by rw [hCS]; positivity
  have hCκ0 : 0 ≤ Cκ := by rw [hCκ]; positivity
  have hC40 : 0 < CS + Cκ := by linarith
  refine ⟨min 1 (min (1 / (q * w)) (min (c / (2 * (1 + c) * B)) (ε / (2 * (CS + Cκ))))),
    by positivity, ?_⟩
  intro t ht hρle x hx
  rw [← hξ]
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / t := ⟨_, rfl⟩
  rw [← hρ] at hρle ⊢
  have hρ0 : 0 < ρ := hρ ▸ div_pos hh ht
  have r1 : ρ ≤ 1 := hρle.trans (min_le_left _ _)
  have r2 : ρ ≤ 1 / (q * w) := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r3 : ρ ≤ c / (2 * (1 + c) * B) :=
    hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r4 : ρ ≤ ε / (2 * (CS + Cκ)) :=
    hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ0, r1]
  have hqρw : q * (ρ * w) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at r2; linarith only [r2]
  have hqρ0 : 0 ≤ (q : ℝ) * ρ := by positivity
  have hqρ : q * ρ ≤ 1 := by nlinarith only [hqρw, hqρ0, hw1]
  have hmem1 : testPt s (q * ρ) ∈ phaseBox := testPt_mem_of_le_one s hqρ0 hqρ
  by_cases hcase : ξ * ρ ^ 2 ≤
      |subsSRe s h t q 1 (testPt s (q * ρ)) - x / (x + subsTildeD s h (testPt s (q * ρ)))|
  · refine ⟨testPt s (q * ρ), hmem1, le_trans ?_ hcase⟩
    nlinarith only [sq_nonneg ρ, hε]
  rw [not_le] at hcase
  -- the member's range
  have hx' : x ≤ (q : ℝ) ^ 2 * ρ ^ 2 * (1 + η * ρ ^ 2) := by
    have h1 := subsSRe_one_sub_le s hh ht hq hmem1
    rw [smul_testPt, inv_mul_cancel_left₀ (by positivity), subsTransfer_eq,
      subsTildeD_testPt s hh.ne', ← hρ, ← hc, ← hYdef] at h1
    rw [subsTildeD_testPt s hh.ne', ← hc] at hcase
    have h2 := frac_le_ideal (w := 1) hρ0 hc0 (gcos_nonneg ρ)
      (by have := gcos_ge_quartic ρ; simpa using this)
    simp only [one_pow, mul_one] at h2
    have hk : x / (x + c * gcos (q * ρ)) ≤ 1 / (1 + c) + B * ρ ^ 2 := by
      have a1 := (abs_lt.1 hcase).1
      have a2 := (abs_le.1 h1).2
      rw [hB]
      linarith only [a1, a2, h2]
    have hsmall : B * ρ ^ 2 ≤ c / (2 * (1 + c)) := by
      have h3 := mul_le_mul_of_nonneg_left r3 hB0.le
      rw [show B * (c / (2 * (1 + c) * B)) = c / (2 * (1 + c)) by field_simp] at h3
      nlinarith only [h3, hρ2, hB0]
    rw [hη]
    exact range_le_of_close hx hc0 (by positivity) hρ0 hB0.le (gcos_nonneg _)
      (by have := gcos_le_sq (q * ρ); rw [mul_pow] at this; exact this) hk hsmall
  -- the second test point
  have hz0 : 0 ≤ q * (ρ * w) := by positivity
  refine ⟨testPt s (q * (ρ * w)), testPt_mem_of_le_one s hz0 hqρw, ?_⟩
  have hS := subsSRe_testPt_ge s hh ht hq (w := w) hw0.le (by rw [← hρ]; exact hqρw)
  rw [← hρ, ← hc, ← hY0def] at hS
  rw [subsTildeD_testPt s hh.ne', ← hc]
  have hz1 : (q * (ρ * w)) ^ 2 ≤ 1 := pow_le_one₀ hz0 hqρw
  have ez : (q : ℝ) ^ 2 * ρ ^ 2 * w ^ 2 = (q * (ρ * w)) ^ 2 := by ring
  have hκ := coarse_le_ideal (w := w) (Gq := gcos (q * (ρ * w))) hx
    (by positivity : (0 : ℝ) < (q : ℝ) ^ 2) hρ0 hη0 hc0 hx' (by rw [ez]; linarith only [hz1])
    (by
      have := gcos_ge_quartic (q * (ρ * w))
      calc (q : ℝ) ^ 2 * ρ ^ 2 * w ^ 2 * (1 - (q : ℝ) ^ 2 * ρ ^ 2 * w ^ 2 / 12) =
            (q * (ρ * w)) ^ 2 - (q * (ρ * w)) ^ 4 / 12 := by ring
        _ ≤ _ := this)
  have hbr := bracket_ge (Y0 := Y0) hc1 hw1 (by linarith only [hQ4] : (1 : ℝ) ≤ (q : ℝ) ^ 2) hη0
    hε.le hξY hwε
  refine le_trans ?_ (le_abs_self _)
  have hρ4 : ρ ^ 4 * (CS + Cκ) ≤ ρ ^ 2 * (ε / 2) := by
    have h3 := mul_le_mul_of_nonneg_left r4 hC40.le
    rw [show (CS + Cκ) * (ε / (2 * (CS + Cκ))) = ε / 2 by field_simp] at h3
    have h4 : ρ ^ 2 * (CS + Cκ) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_right hρ2 hC40.le) (by linarith only [h3])
    calc ρ ^ 4 * (CS + Cκ) = ρ ^ 2 * (ρ ^ 2 * (CS + Cκ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg ρ)
  have hbr' := mul_le_mul_of_nonneg_left hbr (sq_nonneg ρ)
  rw [← hCκ] at hκ
  rw [← hCS] at hS
  generalize 1 / (1 + c * w ^ 2) = i at hS hκ hbr'
  generalize c * w ^ 4 / (12 * (1 + c * w ^ 2) ^ 2) = α at hS hbr'
  generalize c * w ^ 2 * (η + (q : ℝ) ^ 2 * w ^ 2 / 12) / (1 + c * w ^ 2) ^ 2 = β at hκ hbr'
  linarith only [hS, hκ, hρ4, hbr']

/-! ## Clause (2), index `γ' ≥ 2` -/

/-- `(1 + cu)^β ≥ 1 + c((1 + u)^β - 1)` for `β, c ≥ 1` and `u ≥ 0`: the convexity of `y ↦ y^β`
between `1` and `1 + cu`. -/
theorem rpow_dilate_ge {β c u : ℝ} (hβ : 1 ≤ β) (hc : 1 ≤ c) (hu : 0 ≤ u) :
    1 + c * ((1 + u) ^ β - 1) ≤ (1 + c * u) ^ β := by
  have hc0 : 0 < c := by linarith
  have h1 : ((1 - 1 / c) • (1 : ℝ) + (1 / c) • (1 + c * u)) ^ β ≤
      (1 - 1 / c) • (1 : ℝ) ^ β + (1 / c) • (1 + c * u) ^ β :=
    (convexOn_rpow hβ).2 (Set.mem_Ici.2 zero_le_one) (Set.mem_Ici.2 (by positivity))
      (by rw [sub_nonneg, div_le_one hc0]; exact hc) (by positivity) (by ring)
  simp only [smul_eq_mul, Real.one_rpow] at h1
  have e : (1 - 1 / c) * 1 + 1 / c * (1 + c * u) = 1 + u := by field_simp; ring
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
  have e2 : c * ((1 - 1 / c) * 1 + 1 / c * (1 + c * u) ^ β) = c - 1 + (1 + c * u) ^ β := by
    field_simp
  linarith

/-- If `(1 + u)^n ≥ 1.9` then `(1 + 3.98u)^n ≥ 6.27`, for `n ≥ 2`. -/
theorem pow_far {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : 0 ≤ u) (h : 19 / 10 ≤ (1 + u) ^ n) :
    627 / 100 ≤ (1 + 398 / 100 * u) ^ n := by
  have hβ : (1 : ℝ) ≤ (n : ℝ) / 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have h1u : 0 ≤ 1 + u := by linarith
  have h1cu : 0 ≤ 1 + 398 / 100 * u := by positivity
  have sq : ∀ y : ℝ, 0 ≤ y → (y ^ ((n : ℝ) / 2)) ^ 2 = y ^ n := by
    intro y hy
    rw [← Real.rpow_natCast (y ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hy, ← Real.rpow_natCast y n]
    congr 1
    push_cast
    ring
  have hA2 := sq _ h1u
  have hB2 := sq _ h1cu
  have hconv : 1 + 398 / 100 * ((1 + u) ^ ((n : ℝ) / 2) - 1) ≤
      (1 + 398 / 100 * u) ^ ((n : ℝ) / 2) := rpow_dilate_ge hβ (by norm_num) hu
  have hA0 : 0 ≤ (1 + u) ^ ((n : ℝ) / 2) := Real.rpow_nonneg h1u _
  generalize (1 + u) ^ ((n : ℝ) / 2) = A at hA2 hconv hA0
  generalize (1 + 398 / 100 * u) ^ ((n : ℝ) / 2) = B at hB2 hconv
  have hA1 : 1378 / 1000 ≤ A := by
    by_contra hlt
    rw [not_le] at hlt
    have : A ^ 2 < 19 / 10 := by nlinarith
    linarith
  have hBL : 250444 / 100000 ≤ B := by linarith
  rw [← hB2]
  nlinarith

/-- **`Ŝ` at an axis point `(ρ_q j, 0)`.** -/
theorem subsSRe_axis_sub_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {j : ℝ} (hj : 0 ≤ j) (hz : q * (h / t * j) ≤ 1) :
    |subsSRe s h t q 1 ![q * (h / t * j), 0] - 1 / (1 + j ^ 2)| ≤
      (h / t) ^ 2 * ((subsYq s h q).toReal + j ^ 4 / 12) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hρ0 : 0 < h / t := div_pos hh ht
  have hz0 : 0 ≤ q * (h / t * j) := by positivity
  have hmem : (![q * (h / t * j), 0] : Fin 2 → ℝ) ∈ phaseBox :=
    axis_mem_phaseBox (by rw [abs_of_nonneg hz0]; linarith [Real.pi_gt_three])
  have h1 := subsSRe_one_sub_le s hh ht hq hmem
  rw [smul_axis, inv_mul_cancel_left₀ hqR.ne', subsTransfer_eq, subsTildeD_axis s hh.ne'] at h1
  have hG0 := gcos_nonneg (h / t * j)
  have hG1 : gcos (h / t * j) ≤ (h / t) ^ 2 * j ^ 2 := by
    have := gcos_le_sq (h / t * j); rwa [mul_pow] at this
  have hG3 : (h / t) ^ 2 * j ^ 2 - (h / t) ^ 4 * j ^ 4 / 12 ≤ gcos (h / t * j) := by
    have := gcos_ge_quartic (h / t * j); simpa only [mul_pow] using this
  have lo := frac_ge_ideal (c := 1) hρ0 one_pos hG0 hG1
  have hi := frac_le_ideal (c := 1) hρ0 one_pos hG0 hG3
  simp only [one_mul] at lo hi
  have h0 : 0 ≤ (h / t) ^ 2 * (j ^ 4 / 12) := by positivity
  have hY : 0 ≤ (h / t) ^ 2 * (subsYq s h q).toReal := by positivity
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2]

theorem axis_mem_of_le_one {z : ℝ} (hz0 : 0 ≤ z) (hz : z ≤ 1) :
    (![z, 0] : Fin 2 → ℝ) ∈ phaseBox :=
  axis_mem_phaseBox (by rw [abs_of_nonneg hz0]; linarith [Real.pi_gt_three])

/-- **Clause (2), index `γ' ≥ 2`**: every member of index at least `2` is at distance at least
`0.02` from `S` at one of the points `(ρ_q, 0)`, `(2ρ_q, 0)`, for `ρ ≤ ρ₀`. -/
theorem index_ge_two_far (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ t : ℝ, 0 < t → h / t ≤ ρ₀ → ∀ n : ℕ, 2 ≤ n → ∀ x : ℝ, 0 < x →
      ∃ Θ ∈ phaseBox,
        (1 / 50 : ℝ) ≤ |subsSRe s h t q 1 Θ - (x / (x + subsTildeD s h Θ)) ^ n| := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = (subsYq s h q).toReal := ⟨_, rfl⟩
  have hY : 0 ≤ Y := hYdef ▸ ENNReal.toReal_nonneg
  refine ⟨min 1 (min (1 / (200 * (Y + 4 / 3))) (3 / (200 * (q : ℝ) ^ 2))), by positivity, ?_⟩
  intro t ht hρle n hn x hx
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / t := ⟨_, rfl⟩
  rw [← hρ] at hρle
  have hρ0 : 0 < ρ := hρ ▸ div_pos hh ht
  have r1 : ρ ≤ 1 := hρle.trans (min_le_left _ _)
  have r2 : ρ ≤ 1 / (200 * (Y + 4 / 3)) := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r3 : ρ ≤ 3 / (200 * (q : ℝ) ^ 2) :=
    hρle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith
  have hυ : ρ ^ 2 * (Y + 4 / 3) ≤ 1 / 200 := by
    rw [le_div_iff₀ (by positivity)] at r2
    nlinarith
  have hz2 : (q * ρ) ^ 2 ≤ 3 / 200 := by
    rw [le_div_iff₀ (by positivity)] at r3
    have : (q : ℝ) ^ 2 * ρ ^ 2 ≤ (q : ℝ) ^ 2 * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
    rw [mul_pow]
    linarith
  have hz0 : 0 ≤ (q : ℝ) * ρ := by positivity
  have hzhalf : (q : ℝ) * ρ ≤ 1 / 2 := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith
  have b1 := subsSRe_axis_sub_le s hh ht hq (j := 1) zero_le_one
    (by rw [← hρ, mul_one]; linarith)
  have b2 := subsSRe_axis_sub_le s hh ht hq (j := 2) (by norm_num)
    (by rw [← hρ]; linarith)
  rw [← hρ, ← hYdef] at b1 b2
  rw [mul_one] at b1
  have h112 : ρ ^ 2 * (Y + 1 ^ 4 / 12) ≤ 1 / 200 := by nlinarith [sq_nonneg ρ]
  have h212 : ρ ^ 2 * (Y + 2 ^ 4 / 12) ≤ 1 / 200 := by linarith
  by_cases hc1 : (1 / 50 : ℝ) ≤
      |subsSRe s h t q 1 ![q * ρ, 0] - (x / (x + subsTildeD s h ![q * ρ, 0])) ^ n|
  · exact ⟨_, axis_mem_of_le_one hz0 (by linarith), hc1⟩
  rw [not_le, subsTildeD_axis s hh.ne'] at hc1
  refine ⟨![q * (ρ * 2), 0], axis_mem_of_le_one (by positivity) (by linarith), ?_⟩
  rw [subsTildeD_axis s hh.ne']
  have hG1 : gcos (q * ρ) ≤ (q * ρ) ^ 2 := gcos_le_sq _
  have hG2 : 398 / 100 * gcos (q * ρ) ≤ gcos (q * (ρ * 2)) := by
    have h4 := gcos_ge_quartic (q * (ρ * 2))
    have e2 : (q * (ρ * 2)) ^ 2 = 4 * (q * ρ) ^ 2 := by ring
    have e4 : (q * (ρ * 2)) ^ 4 = 16 * ((q * ρ) ^ 2 * (q * ρ) ^ 2) := by ring
    have h5 : (q * ρ) ^ 2 * (q * ρ) ^ 2 ≤ 3 / 200 * (q * ρ) ^ 2 :=
      mul_le_mul_of_nonneg_right hz2 (sq_nonneg _)
    rw [e2, e4] at h4
    linarith
  have hG10 : 0 ≤ gcos (q * ρ) := gcos_nonneg _
  generalize gcos (q * ρ) = G1 at hc1 hG1 hG2 hG10
  generalize gcos (q * (ρ * 2)) = G2 at hG2
  have hG20 : 0 ≤ G2 := by linarith
  have hu : 0 ≤ G1 / x := by positivity
  have hxu : x * (G1 / x) = G1 := by field_simp
  have e1 : x / (x + G1) = 1 / (1 + G1 / x) := by field_simp
  have e2 : x / (x + G2) ≤ 1 / (1 + 398 / 100 * (G1 / x)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hz1lt : (1 / (1 + G1 / x)) ^ n < 525 / 1000 := by
    rw [← e1]; linarith [(abs_lt.1 hc1).1, (abs_le.1 b1).2]
  have hpow : 19 / 10 ≤ (1 + G1 / x) ^ n := by
    rw [one_div_pow, div_lt_iff₀ (by positivity)] at hz1lt
    linarith
  have hfar := pow_far hn hu hpow
  have hz2le : (x / (x + G2)) ^ n ≤ 16 / 100 := by
    calc (x / (x + G2)) ^ n ≤ (1 / (1 + 398 / 100 * (G1 / x))) ^ n :=
          pow_le_pow_left₀ (by positivity) e2 n
      _ = 1 / (1 + 398 / 100 * (G1 / x)) ^ n := one_div_pow _ _
      _ ≤ 1 / (627 / 100) := one_div_le_one_div_of_le (by norm_num) hfar
      _ ≤ 16 / 100 := by norm_num
  refine le_trans ?_ (le_abs_self _)
  linarith [(abs_le.1 b2).1]

/-! ## Clause (2) -/

theorem norm_subsS_sub_coarse (s : PlaneStencil) {h t t' : ℝ} (hh : 0 < h) (ht : 0 < t)
    (ht' : 0 < t') {q : ℕ} (hq : 2 ≤ q) (Θ : Fin 2 → ℝ) :
    ‖gridFourier (subsS s h t q) Θ - gridFourier (coarseMember s h q t') Θ‖ =
      |subsSRe s h t q 1 Θ - (q * h / t') ^ 2 / ((q * h / t') ^ 2 + subsTildeD s h Θ)| := by
  rw [gridFourier_subsS s hh ht hq, gridFourier_coarseMember s hh ht' (by omega),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem norm_subsS_sub_kpow (s : PlaneStencil) {h t t' : ℝ} (hh : 0 < h) (ht : 0 < t)
    (ht' : 0 < t') {q : ℕ} (hq : 2 ≤ q) (n : ℕ) (Θ : Fin 2 → ℝ) :
    ‖gridFourier (subsS s h t q) Θ - gridFourier (kpow (coarseMember s h q t') n) Θ‖ =
      |subsSRe s h t q 1 Θ -
        ((q * h / t') ^ 2 / ((q * h / t') ^ 2 + subsTildeD s h Θ)) ^ n| := by
  rw [gridFourier_subsS s hh ht hq, gridFourier_kpow_coarseMember s hh ht' (by omega),
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- **`prop:subsampling-discrepancy`(2).** At a fixed `h > 0`, with `t = h/ρ`: `ξ_q > 0`;
`liminf_{ρ → 0} ρ⁻² inf_{t' > 0} sup_{Θ ∈ Π} |Ŝ - κ̂'_{t'}| ≥ ξ_q`; for all small `ρ` every member
of index `γ' ≥ 2` and any range is at sup distance at least `0.02` from `S`; so no member of any
index and range is closer than order `ρ²`. -/
theorem subsampling_discrepancy_2 (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) {h : ℝ}
    (hh : 0 < h) :
    0 < subsFloor s h q ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t' : ℝ, 0 < t' → ∃ Θ ∈ phaseBox,
        (subsFloor s h q - ε) * ρ ^ 2 ≤
          ‖gridFourier (subsS s h (h / ρ) q) Θ - gridFourier (coarseMember s h q t') Θ‖) ∧
      (∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ γ' : ℕ, 2 ≤ γ' → ∀ t' : ℝ, 0 < t' → ∃ Θ ∈ phaseBox,
        (1 / 50 : ℝ) ≤ ‖gridFourier (subsS s h (h / ρ) q) Θ -
          gridFourier (kpow (coarseMember s h q t') γ') Θ‖) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ γ' : ℕ, 1 ≤ γ' → ∀ t' : ℝ, 0 < t' →
        ∃ Θ ∈ phaseBox, c * ρ ^ 2 ≤ ‖gridFourier (subsS s h (h / ρ) q) Θ -
          gridFourier (kpow (coarseMember s h q t') γ') Θ‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hξ := subsFloor_pos s hh hq
  refine ⟨hξ, ?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨ρ₀, hρ₀, H⟩ := index_one_lower s hh hq hε
    filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ t' ht'
    have ht : 0 < h / ρ := div_pos hh hρ.1
    obtain ⟨Θ, hΘ, hb⟩ := H (h / ρ) ht (by rw [div_div_self_pos hh]; exact hρ.2)
      ((q * h / t') ^ 2) (by positivity)
    rw [div_div_self_pos hh] at hb
    exact ⟨Θ, hΘ, by rw [norm_subsS_sub_coarse s hh ht ht' hq]; exact hb⟩
  · obtain ⟨ρ₀, hρ₀, H⟩ := index_ge_two_far s hh hq
    filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ γ' hγ' t' ht'
    have ht : 0 < h / ρ := div_pos hh hρ.1
    obtain ⟨Θ, hΘ, hb⟩ := H (h / ρ) ht (by rw [div_div_self_pos hh]; exact hρ.2) γ' hγ'
      ((q * h / t') ^ 2) (by positivity)
    exact ⟨Θ, hΘ, by rw [norm_subsS_sub_kpow s hh ht ht' hq]; exact hb⟩
  · obtain ⟨ρ₁, hρ₁, H1⟩ := index_one_lower s hh hq (half_pos hξ)
    obtain ⟨ρ₂, hρ₂, H2⟩ := index_ge_two_far s hh hq
    refine ⟨min (subsFloor s h q / 2) (1 / 50), by positivity, ?_⟩
    filter_upwards [Ioc_mem_nhdsGT (lt_min hρ₁ (lt_min hρ₂ one_pos))] with ρ hρ γ' hγ' t' ht'
    have ht : 0 < h / ρ := div_pos hh hρ.1
    have l1 : ρ ≤ ρ₁ := hρ.2.trans (min_le_left _ _)
    have l2 : ρ ≤ ρ₂ := hρ.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have l3 : ρ ≤ 1 := hρ.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hρ21 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1.le l3
    have m1 : min (subsFloor s h q / 2) (1 / 50) ≤ subsFloor s h q / 2 := min_le_left _ _
    have m2 : min (subsFloor s h q / 2) (1 / 50) ≤ 1 / 50 := min_le_right _ _
    have m0 : 0 < min (subsFloor s h q / 2) (1 / 50) := by positivity
    rcases Nat.lt_or_ge γ' 2 with h2 | h2
    · obtain rfl : γ' = 1 := by omega
      obtain ⟨Θ, hΘ, hb⟩ := H1 (h / ρ) ht (by rw [div_div_self_pos hh]; exact l1)
        ((q * h / t') ^ 2) (by positivity)
      rw [div_div_self_pos hh] at hb
      refine ⟨Θ, hΘ, ?_⟩
      rw [norm_subsS_sub_kpow s hh ht ht' hq, pow_one]
      refine le_trans ?_ hb
      nlinarith [sq_nonneg ρ]
    · obtain ⟨Θ, hΘ, hb⟩ := H2 (h / ρ) ht (by rw [div_div_self_pos hh]; exact l2) γ' h2
        ((q * h / t') ^ 2) (by positivity)
      refine ⟨Θ, hΘ, ?_⟩
      rw [norm_subsS_sub_kpow s hh ht ht' hq]
      refine le_trans ?_ hb
      nlinarith

/-! ## Clause (4), the lower bound -/

/-- `|aⁿ - bⁿ| ≥ |a - b| a₀ⁿ⁻¹` for `a ≥ a₀ ≥ 0`, `b ≥ 0`. -/
theorem abs_pow_sub_pow_ge {a b a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ha : a₀ ≤ a) (hb : 0 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) : |a - b| * a₀ ^ (n - 1) ≤ |a ^ n - b ^ n| := by
  have ha0 : 0 ≤ a := ha₀.trans ha
  have hsum : a₀ ^ (n - 1) ≤ ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) := by
    have h1 : a ^ (n - 1) * b ^ (n - 1 - (n - 1)) ≤
        ∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i) :=
      Finset.single_le_sum (f := fun i => a ^ i * b ^ (n - 1 - i))
        (fun i _ => mul_nonneg (pow_nonneg ha0 _) (pow_nonneg hb _))
        (Finset.mem_range.2 (by omega))
    rw [Nat.sub_self, pow_zero, mul_one] at h1
    exact (pow_le_pow_left₀ ha₀ ha _).trans h1
  rw [← geom_sum₂_mul, abs_mul, abs_of_nonneg ((pow_nonneg ha₀ _).trans hsum), mul_comm]
  exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)

/-- Two transfers `1/(1 + v)`, `1/(1 + u)` at distance `d ≤ 1/10`, the first at least `1/5`, have
exponents at distance at most `50d`. -/
theorem exponent_sub_le {ρ x g G d : ℝ} (hρ : 0 < ρ) (hx : 0 < x) (hg : 0 ≤ g) (hG : 0 ≤ G)
    (hm : 1 / 5 ≤ ρ ^ 2 / (ρ ^ 2 + g)) (hd : d ≤ 1 / 10)
    (hclose : |ρ ^ 2 / (ρ ^ 2 + g) - x / (x + G)| ≤ d) :
    |G / x - g / ρ ^ 2| ≤ 50 * d := by
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have e : ρ ^ 2 / (ρ ^ 2 + g) - x / (x + G) =
      (G / x - g / ρ ^ 2) * (ρ ^ 2 / (ρ ^ 2 + g) * (x / (x + G))) := by
    field_simp
    ring
  generalize ρ ^ 2 / (ρ ^ 2 + g) = m at hm hclose e
  have hκ0 : 0 ≤ x / (x + G) := by positivity
  generalize x / (x + G) = κ at hclose e hκ0
  have hκ : 1 / 10 ≤ κ := by linarith [(abs_le.1 hclose).2]
  have hmκ : 1 / 50 ≤ m * κ := by nlinarith
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ m * κ)] at hclose
  nlinarith [abs_nonneg (G / x - g / ρ ^ 2)]

/-- **The cross term of the two axis points**: `g₂G₁ - g₁G₂ ≥ Q(Q - 1)a³ - Q³a⁴`, `a = ρ²`. -/
theorem cross_ge {a Q g1 g2 G1 G2 : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hQ : 1 ≤ Q)
    (hQa : Q * a ≤ 1) (hg1 : g1 ≤ a - a ^ 2 / 12 + a ^ 3 / 360) (hg10 : 0 ≤ g1)
    (hg2 : 4 * a - 4 / 3 * a ^ 2 ≤ g2) (hG1 : Q * a - Q ^ 2 * a ^ 2 / 12 ≤ G1)
    (hG2 : G2 ≤ 4 * Q * a - 4 / 3 * Q ^ 2 * a ^ 2 + 8 / 45 * Q ^ 3 * a ^ 3) (hG20 : 0 ≤ G2) :
    Q * (Q - 1) * a ^ 3 - Q ^ 3 * a ^ 4 ≤ g2 * G1 - g1 * G2 := by
  have hQ0 : 0 < Q := by linarith
  have l1 : 0 ≤ 4 * a - 4 / 3 * a ^ 2 := by nlinarith
  have l2 : 0 ≤ Q * a - Q ^ 2 * a ^ 2 / 12 := by nlinarith [mul_nonneg hQ0.le ha0]
  have p1 : (4 * a - 4 / 3 * a ^ 2) * (Q * a - Q ^ 2 * a ^ 2 / 12) ≤ g2 * G1 :=
    mul_le_mul hg2 hG1 l2 (l1.trans hg2)
  have p2 : g1 * G2 ≤ (a - a ^ 2 / 12 + a ^ 3 / 360) *
      (4 * Q * a - 4 / 3 * Q ^ 2 * a ^ 2 + 8 / 45 * Q ^ 3 * a ^ 3) :=
    mul_le_mul hg1 hG2 hG20 (hg10.trans hg1)
  have e : (4 * a - 4 / 3 * a ^ 2) * (Q * a - Q ^ 2 * a ^ 2 / 12) -
      (a - a ^ 2 / 12 + a ^ 3 / 360) *
        (4 * Q * a - 4 / 3 * Q ^ 2 * a ^ 2 + 8 / 45 * Q ^ 3 * a ^ 3) -
      (Q * (Q - 1) * a ^ 3 - Q ^ 3 * a ^ 4) =
      37 / 45 * (Q ^ 3 * a ^ 4) - 1 / 90 * (Q * a ^ 4) +
        (2 / 135 * Q ^ 3 + Q ^ 2 / 270) * a ^ 5 - 1 / 2025 * (Q ^ 3 * a ^ 6) := by
    ring
  have h1 : Q * a ^ 4 ≤ Q ^ 3 * a ^ 4 :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (Q - 1)]) (by positivity)
  have h2 : Q ^ 3 * a ^ 6 ≤ Q ^ 3 * a ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ha0 ha1 (by norm_num)) (by positivity)
  have h3 : 0 ≤ (2 / 135 * Q ^ 3 + Q ^ 2 / 270) * a ^ 5 := by positivity
  have h4 : 0 ≤ Q ^ 3 * a ^ 4 := by positivity
  linarith

/-- **`Ŝ_γ` is `m(Θ/q)^γ` up to `ρ⁴`**, for `γ ≥ 2` and `ρ² ≤ c_q`. -/
theorem subsSRe_pow_sub_le (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 0 < q) {γ : ℕ} (hγ : 2 ≤ γ) (hρ : (h / t) ^ 2 ≤ aliasC q) {Θ : Fin 2 → ℝ}
    (hΘ : Θ ∈ phaseBox) :
    |subsSRe s h t q γ Θ - subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ| ≤
      (h / t) ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) := by
  have hc := aliasC_pos (q := q) hq
  have hr0 : 0 ≤ (h / t) ^ 2 / aliasC q := by positivity
  have hr1 : (h / t) ^ 2 / aliasC q ≤ 1 := (div_le_one hc).2 hρ
  have bd : ∀ Θ' ∈ phaseBox,
      aliasSum s h t q γ Θ' ≤ (h / t) ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) := by
    intro Θ' hΘ'
    calc aliasSum s h t q γ Θ' ≤ (q : ℝ) ^ 2 * ((h / t) ^ 2 / aliasC q) ^ γ :=
          aliasSum_le_pow s hh ht hq γ hΘ'
      _ ≤ (q : ℝ) ^ 2 * ((h / t) ^ 2 / aliasC q) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hγ) (by positivity)
      _ = _ := by rw [div_pow]; ring
  rw [subsSRe]
  exact (renorm_sub_le (pow_nonneg (subsTransfer_pos hh ht _).le _)
    (pow_le_one₀ (subsTransfer_pos hh ht _).le (subsTransfer_le_one hh ht _))
    (aliasSum_nonneg s hh ht q γ Θ) (aliasSum_nonneg s hh ht q γ 0)).trans
      (max_le (bd Θ hΘ) (bd 0 zero_mem_phaseBox))

/-- **A member close to `S_γ` at an axis point** has its exponent there close to the
subsample's. -/
theorem gamma_axis_close (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {q : ℕ}
    (hq : 2 ≤ q) {γ : ℕ} (hγ : 2 ≤ γ) {j : ℝ} (hj : 0 ≤ j) (hz : q * (h / t * j) ≤ 1)
    (hmj : (1 / 5 : ℝ) ≤ 1 / (1 + j ^ 2)) {x : ℝ} (hx : 0 < x) {c : ℝ}
    (hρ : (h / t) ^ 2 ≤ aliasC q) (hK : (h / t) ^ 2 * ((q : ℝ) ^ 2 / aliasC q ^ 2) ≤ c)
    (hd : 2 * c * 5 ^ (γ - 1) * (h / t) ^ 2 ≤ 1 / 10)
    (hclose : |subsSRe s h t q γ ![q * (h / t * j), 0] -
      (x / (x + gcos (q * (h / t * j)))) ^ γ| < c * (h / t) ^ 2) :
    |gcos (q * (h / t * j)) / x - gcos (h / t * j) / (h / t) ^ 2| ≤
      50 * (2 * c * 5 ^ (γ - 1) * (h / t) ^ 2) := by
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hρ0 : 0 < h / t := div_pos hh ht
  have hz0 : 0 ≤ q * (h / t * j) := by positivity
  have hS := subsSRe_pow_sub_le s hh ht hq0 hγ hρ (axis_mem_of_le_one hz0 hz)
  rw [smul_axis, inv_mul_cancel_left₀ hqR.ne', subsTransfer_eq, subsTildeD_axis s hh.ne'] at hS
  have hG0 := gcos_nonneg (h / t * j)
  have hG1 : gcos (h / t * j) ≤ (h / t) ^ 2 * j ^ 2 := by
    have := gcos_le_sq (h / t * j); rwa [mul_pow] at this
  have lo := frac_ge_ideal (c := 1) hρ0 one_pos hG0 hG1
  simp only [one_mul] at lo
  have hm : 1 / 5 ≤ (h / t) ^ 2 / ((h / t) ^ 2 + gcos (h / t * j)) := hmj.trans lo
  have hGq0 := gcos_nonneg (q * (h / t * j))
  refine exponent_sub_le hρ0 hx hG0 hGq0 hm hd ?_
  have hκ0 : 0 ≤ x / (x + gcos (q * (h / t * j))) := by positivity
  generalize (h / t) ^ 2 / ((h / t) ^ 2 + gcos (h / t * j)) = m at hS hm
  generalize x / (x + gcos (q * (h / t * j))) = κ at hclose hκ0
  generalize subsSRe s h t q γ ![q * (h / t * j), 0] = S at hS hclose
  have h4 : (h / t) ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) ≤ c * (h / t) ^ 2 := by
    calc (h / t) ^ 4 * ((q : ℝ) ^ 2 / aliasC q ^ 2) =
          (h / t) ^ 2 * ((h / t) ^ 2 * ((q : ℝ) ^ 2 / aliasC q ^ 2)) := by ring
      _ ≤ (h / t) ^ 2 * c := mul_le_mul_of_nonneg_left hK (sq_nonneg _)
      _ = _ := mul_comm _ _
  have h5 : |m ^ γ - κ ^ γ| ≤ 2 * c * (h / t) ^ 2 := by
    have := abs_sub_le (m ^ γ) S (κ ^ γ)
    rw [abs_sub_comm (m ^ γ) S] at this
    linarith
  have h6 := abs_pow_sub_pow_ge (a₀ := 1 / 5) (by norm_num) hm hκ0 (n := γ) (by omega)
  have e5 : (1 / 5 : ℝ) ^ (γ - 1) * 5 ^ (γ - 1) = 1 := by rw [← mul_pow]; norm_num
  calc |m - κ| = |m - κ| * (1 / 5 : ℝ) ^ (γ - 1) * 5 ^ (γ - 1) := by rw [mul_assoc, e5, mul_one]
    _ ≤ 2 * c * (h / t) ^ 2 * 5 ^ (γ - 1) :=
        mul_le_mul_of_nonneg_right (h6.trans h5) (by positivity)
    _ = _ := by ring

/-- **Clause (4), the lower bound, in real form**: every member of index `γ` and any range is at
distance at least `cρ²` from `S_γ` at one of the points `(ρ_q, 0)`, `(2ρ_q, 0)`, for `ρ ≤ ρ₀`. -/
theorem index_gamma_lower (s : PlaneStencil) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ}
    (hγ : 2 ≤ γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ t : ℝ, 0 < t → h / t ≤ ρ₀ → ∀ x : ℝ, 0 < x →
      ∃ Θ ∈ phaseBox,
        c * (h / t) ^ 2 ≤ |subsSRe s h t q γ Θ - (x / (x + subsTildeD s h Θ)) ^ γ| := by
  have hq0 : 0 < q := by omega
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hAC := aliasC_pos (q := q) hq0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (q : ℝ) ^ 2 := ⟨_, rfl⟩
  have hQ4 : 4 ≤ Q := by rw [hQ]; nlinarith
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 5 ^ (γ - 1) := ⟨_, rfl⟩
  have hp0 : 0 < p := by rw [hp]; positivity
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (Q - 1) / (1000 * p) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; exact div_pos (by linarith) (by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = Q / aliasC q ^ 2 := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; exact div_pos (by linarith) (by positivity)
  refine ⟨c, hc0, min 1 (min (aliasC q) (min (c / K) (min (1 / (2 * q))
    ((Q - 1) / (4 * Q ^ 2))))), ?_, ?_⟩
  · have : 0 < (Q - 1) / (4 * Q ^ 2) := div_pos (by linarith) (by positivity)
    positivity
  intro t ht hρle x hx
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / t := ⟨_, rfl⟩
  rw [← hρ] at hρle ⊢
  have hρ0 : 0 < ρ := hρ ▸ div_pos hh ht
  have r1 : ρ ≤ 1 := hρle.trans (min_le_left _ _)
  have r2 : ρ ≤ aliasC q := hρle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have r3 : ρ ≤ c / K :=
    hρle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have r4 : ρ ≤ 1 / (2 * q) := hρle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have r5 : ρ ≤ (Q - 1) / (4 * Q ^ 2) := hρle.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ2 : ρ ^ 2 ≤ ρ := by nlinarith only [hρ0, r1]
  have hρ21 : ρ ^ 2 ≤ 1 := hρ2.trans r1
  have hzq : (q : ℝ) * (ρ * 2) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at r4; linarith only [r4]
  have hz0 : 0 ≤ (q : ℝ) * ρ := by positivity
  have hz1 : (q : ℝ) * (ρ * 1) ≤ 1 := by linarith only [hzq, hz0]
  have hQa : Q * ρ ^ 2 ≤ 1 := by
    have : (q * ρ) ^ 2 ≤ 1 := pow_le_one₀ hz0 (by linarith only [hzq, hz0])
    rw [hQ, ← mul_pow]; exact this
  have hρA : ρ ^ 2 ≤ aliasC q := hρ2.trans r2
  have hKc : ρ ^ 2 * ((q : ℝ) ^ 2 / aliasC q ^ 2) ≤ c := by
    rw [← hQ, ← hK]
    rw [le_div_iff₀ hK0] at r3
    exact (mul_le_mul_of_nonneg_right hρ2 hK0.le).trans r3
  have ed : 2 * c * 5 ^ (γ - 1) * ρ ^ 2 = (Q - 1) * ρ ^ 2 / 500 := by
    rw [← hp, hc]; field_simp; ring
  have hd : 2 * c * 5 ^ (γ - 1) * ρ ^ 2 ≤ 1 / 10 := by
    rw [ed]; nlinarith only [hQa, hρ0, sq_nonneg ρ]
  by_contra hno
  simp only [not_exists, not_and, not_le] at hno
  have c1 := hno _ (axis_mem_of_le_one (by positivity) hz1)
  have c2 := hno _ (axis_mem_of_le_one (by positivity) hzq)
  rw [subsTildeD_axis s hh.ne'] at c1 c2
  have k1 := gamma_axis_close s hh ht hq hγ (j := 1) zero_le_one (by rw [← hρ]; exact hz1)
    (by norm_num) hx (c := c) (by rw [← hρ]; exact hρA) (by rw [← hρ]; exact hKc)
    (by rw [← hρ]; exact hd) (by rw [← hρ]; exact c1)
  have k2 := gamma_axis_close s hh ht hq hγ (j := 2) (by norm_num) (by rw [← hρ]; exact hzq)
    (by norm_num) hx (c := c) (by rw [← hρ]; exact hρA) (by rw [← hρ]; exact hKc)
    (by rw [← hρ]; exact hd) (by rw [← hρ]; exact c2)
  rw [← hρ, ed] at k1 k2
  rw [mul_one] at k1
  -- the four values of `g`
  have a1 := gcos_le_sextic ρ
  have a2 := gcos_ge_quartic (ρ * 2)
  have a3 := gcos_ge_quartic (q * ρ)
  have a4 := gcos_le_sextic (q * (ρ * 2))
  have a5 := gcos_le_sq (q * ρ)
  have a6 := gcos_le_sq (q * (ρ * 2))
  have hX := cross_ge (a := ρ ^ 2) (Q := Q) (g1 := gcos ρ) (g2 := gcos (ρ * 2))
    (G1 := gcos (q * ρ)) (G2 := gcos (q * (ρ * 2))) (sq_nonneg ρ) hρ21 (by linarith only [hQ4])
    hQa (by rw [show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring, show (ρ ^ 2) ^ 3 = ρ ^ 6 by ring]; exact a1)
    (gcos_nonneg _)
    (by rw [show (4 : ℝ) * ρ ^ 2 - 4 / 3 * (ρ ^ 2) ^ 2 = (ρ * 2) ^ 2 - (ρ * 2) ^ 4 / 12 by ring]
        exact a2)
    (by rw [hQ, show (q : ℝ) ^ 2 * ρ ^ 2 - ((q : ℝ) ^ 2) ^ 2 * (ρ ^ 2) ^ 2 / 12 =
          (q * ρ) ^ 2 - (q * ρ) ^ 4 / 12 by ring]
        exact a3)
    (by rw [hQ, show (4 : ℝ) * (q : ℝ) ^ 2 * ρ ^ 2 - 4 / 3 * ((q : ℝ) ^ 2) ^ 2 * (ρ ^ 2) ^ 2 +
          8 / 45 * ((q : ℝ) ^ 2) ^ 3 * (ρ ^ 2) ^ 3 = (q * (ρ * 2)) ^ 2 - (q * (ρ * 2)) ^ 4 / 12 +
            (q * (ρ * 2)) ^ 6 / 360 by ring]
        exact a4)
    (gcos_nonneg _)
  have hG1 : gcos (q * ρ) ≤ Q * ρ ^ 2 := by rw [hQ, ← mul_pow]; exact a5
  have hG2 : gcos (q * (ρ * 2)) ≤ 4 * (Q * ρ ^ 2) := by
    rw [hQ, show (4 : ℝ) * ((q : ℝ) ^ 2 * ρ ^ 2) = (q * (ρ * 2)) ^ 2 by ring]; exact a6
  have hG10 := gcos_nonneg (q * ρ)
  have hG20 := gcos_nonneg (q * (ρ * 2))
  generalize gcos (q * ρ) = G1 at k1 hX hG1 hG10
  generalize gcos (q * (ρ * 2)) = G2 at k2 hX hG2 hG20
  generalize gcos ρ = g1 at k1 hX
  generalize gcos (ρ * 2) = g2 at k2 hX
  -- `g₂G₁ - g₁G₂ = ρ²((v₁ - u₁)G₂ - (v₂ - u₂)G₁)`
  have hρ2pos : 0 < ρ ^ 2 := by positivity
  have e : g2 * G1 - g1 * G2 =
      ρ ^ 2 * ((G1 / x - g1 / ρ ^ 2) * G2 - (G2 / x - g2 / ρ ^ 2) * G1) := by
    field_simp
    ring
  have b1 : (G1 / x - g1 / ρ ^ 2) * G2 ≤ 50 * ((Q - 1) * ρ ^ 2 / 500) * (4 * (Q * ρ ^ 2)) :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) hG20)
      (mul_le_mul k1 hG2 hG20 (by nlinarith only [hQ4, hρ2pos]))
  have b2 : -(G2 / x - g2 / ρ ^ 2) * G1 ≤ 50 * ((Q - 1) * ρ ^ 2 / 500) * (Q * ρ ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_right (neg_le_abs _) hG10)
      (mul_le_mul k2 hG1 hG10 (by nlinarith only [hQ4, hρ2pos]))
  have hup : g2 * G1 - g1 * G2 ≤ Q * (Q - 1) * (ρ ^ 2) ^ 3 / 2 := by
    rw [e]
    have := mul_le_mul_of_nonneg_left (add_le_add b1 b2) hρ2pos.le
    nlinarith only [this]
  -- the contradiction: `Q(Q - 1)a³/2 ≤ Q³a⁴` and `4Q²a ≤ Q - 1`
  have h7 : 4 * Q ^ 2 * ρ ^ 2 ≤ Q - 1 := by
    rw [le_div_iff₀ (by positivity)] at r5
    nlinarith only [r5, hρ2, hQ4]
  have h8 : 0 < Q * (ρ ^ 2) ^ 3 := by positivity
  nlinarith only [hX, hup, h7, h8, mul_le_mul_of_nonneg_left h7 h8.le, hQ4]

/-- **`prop:subsampling-discrepancy`(4), the lower bound.** -/
theorem subsampling_discrepancy_4_lower (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ}
    (hγ : 2 ≤ γ) {h : ℝ} (hh : 0 < h) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t' : ℝ, 0 < t' →
      ∃ Θ ∈ phaseBox, c * ρ ^ 2 ≤ ‖gridFourier (subsSPow s h (h / ρ) q γ) Θ -
        gridFourier (coarseMember s h q t') Θ ^ γ‖ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨c, hc, ρ₀, hρ₀, H⟩ := index_gamma_lower s hh hq hγ
  refine ⟨c, hc, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hρ₀] with ρ hρ t' ht'
  have ht : 0 < h / ρ := div_pos hh hρ.1
  obtain ⟨Θ, hΘ, hb⟩ := H (h / ρ) ht (by rw [div_div_self_pos hh]; exact hρ.2)
    ((q * h / t') ^ 2) (by positivity)
  rw [div_div_self_pos hh] at hb
  refine ⟨Θ, hΘ, ?_⟩
  rw [gridFourier_subsSPow s hh ht hq (by omega), gridFourier_coarseMember s hh ht' (by omega),
    ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hb

end Pyramids
