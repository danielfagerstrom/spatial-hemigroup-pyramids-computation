/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.CosineBounds
import Pyramids.Helmholtz.NinePointSymbol

/-!
# `prop:nine-point-family-rotation`: the nine-point symbol is rotation covariant at order `h⁴`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:nine-point-family-rotation`. Phase 5,
wave 1e.

By the second form of `lem:nine-point-symbol`, `h²D_9` is a positive combination of `g` at the
four arguments `x`, `y`, `x + y`, `x - y` (`x = hω₁`, `y = hω₂`). The bounds of `lem:cosine-bounds`
summed with those weights give the two displays, since the same weighted sums of the second,
fourth and sixth powers are `h²r²`, `h⁴r⁴` and `h⁶P_6(ω)`, and that of the eighth powers is at most
`(10/3)h⁸r⁸`. The angle clauses follow from `P_6 = r⁶ + 2ω₁²ω₂²r² ∈ [r⁶, (3/2)r⁶]`.
-/

namespace Pyramids

/-- The weighted sum `h²E`, `E := D_9 - r² + h²r⁴/12`, as a combination of the remainders
`g(z) - z² + z⁴/12` at `z = x, y, x + y, x - y`. -/
theorem ninePoint_remainder_eq {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    h ^ 2 * (ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2) =
      2 / 3 * ((gcos (h * ω 0) - (h * ω 0) ^ 2 + (h * ω 0) ^ 4 / 12) +
          (gcos (h * ω 1) - (h * ω 1) ^ 2 + (h * ω 1) ^ 4 / 12)) +
        1 / 6 * ((gcos (h * ω 0 + h * ω 1) - (h * ω 0 + h * ω 1) ^ 2 +
            (h * ω 0 + h * ω 1) ^ 4 / 12) +
          (gcos (h * ω 0 - h * ω 1) - (h * ω 0 - h * ω 1) ^ 2 +
            (h * ω 0 - h * ω 1) ^ 4 / 12)) := by
  have hD := (nine_point_symbol hh ω).2.1
  linear_combination hD

/-- `P_6(ω) ≤ (3/2)|ω|⁶`. -/
theorem sexticP6_le (ω : Fin 2 → ℝ) : sexticP6 ω ≤ 3 / 2 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 := by
  unfold sexticP6
  have h1 : 0 ≤ (ω 0 ^ 2 + ω 1 ^ 2) * (ω 0 ^ 2 - ω 1 ^ 2) ^ 2 := by positivity
  nlinarith [h1]

/-- `a⁸ + b⁸ ≤ (a² + b²)⁴`. -/
theorem pow_eight_add_le (a b : ℝ) : a ^ 8 + b ^ 8 ≤ (a ^ 2 + b ^ 2) ^ 4 := by
  have : (a ^ 2 + b ^ 2) ^ 4 - (a ^ 8 + b ^ 8) =
      a ^ 2 * b ^ 2 * (4 * a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * b ^ 4) := by ring
  have h0 : 0 ≤ a ^ 2 * b ^ 2 * (4 * a ^ 4 + 6 * a ^ 2 * b ^ 2 + 4 * b ^ 4) := by positivity
  linarith

/-- **The first display**: `0 ≤ D_9 - r² + h²r⁴/12 ≤ h⁴P_6/360`. -/
theorem ninePoint_remainder_bounds {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    0 ≤ ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 ∧
      ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 ≤
        h ^ 4 / 360 * sexticP6 ω := by
  have hh2 : 0 < h ^ 2 := by positivity
  have e := ninePoint_remainder_eq hh ω
  have c1 := (cosine_bounds (h * ω 0)).2.1
  have c2 := (cosine_bounds (h * ω 1)).2.1
  have c3 := (cosine_bounds (h * ω 0 + h * ω 1)).2.1
  have c4 := (cosine_bounds (h * ω 0 - h * ω 1)).2.1
  set E := ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2
  have hsix : h ^ 2 * (h ^ 4 / 360 * sexticP6 ω) =
      2 / 3 * ((h * ω 0) ^ 6 / 360 + (h * ω 1) ^ 6 / 360) +
        1 / 6 * ((h * ω 0 + h * ω 1) ^ 6 / 360 + (h * ω 0 - h * ω 1) ^ 6 / 360) := by
    unfold sexticP6; ring
  refine ⟨?_, ?_⟩
  · have : 0 ≤ h ^ 2 * E := by rw [e]; linarith [c1.1, c2.1, c3.1, c4.1]
    exact (mul_nonneg_iff_of_pos_left hh2).1 this
  · have : h ^ 2 * E ≤ h ^ 2 * (h ^ 4 / 360 * sexticP6 ω) := by
      rw [e, hsix]; linarith [c1.2, c2.2, c3.2, c4.2]
    exact le_of_mul_le_mul_left this hh2

/-- **The second display**: `|D_9 - r² + h²r⁴/12 - h⁴P_6/360| ≤ h⁶r⁸/6048`. -/
theorem ninePoint_remainder_fine {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    |ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 -
      h ^ 4 / 360 * sexticP6 ω| ≤ h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048 := by
  have hh2 : 0 < h ^ 2 := by positivity
  have e := ninePoint_remainder_eq hh ω
  have c1 := (cosine_bounds (h * ω 0)).2.2
  have c2 := (cosine_bounds (h * ω 1)).2.2
  have c3 := (cosine_bounds (h * ω 0 + h * ω 1)).2.2
  have c4 := (cosine_bounds (h * ω 0 - h * ω 1)).2.2
  set x := h * ω 0
  set y := h * ω 1
  set F := ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 -
    h ^ 4 / 360 * sexticP6 ω
  have eF : h ^ 2 * F =
      2 / 3 * ((gcos x - x ^ 2 + x ^ 4 / 12 - x ^ 6 / 360) +
          (gcos y - y ^ 2 + y ^ 4 / 12 - y ^ 6 / 360)) +
        1 / 6 * ((gcos (x + y) - (x + y) ^ 2 + (x + y) ^ 4 / 12 - (x + y) ^ 6 / 360) +
          (gcos (x - y) - (x - y) ^ 2 + (x - y) ^ 4 / 12 - (x - y) ^ 6 / 360)) := by
    have hsix : h ^ 2 * (h ^ 4 / 360 * sexticP6 ω) =
        2 / 3 * (x ^ 6 / 360 + y ^ 6 / 360) +
          1 / 6 * ((x + y) ^ 6 / 360 + (x - y) ^ 6 / 360) := by
      simp only [x, y]; unfold sexticP6; ring
    have : h ^ 2 * F = h ^ 2 * (ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
        h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2) - h ^ 2 * (h ^ 4 / 360 * sexticP6 ω) := by
      simp only [F]; ring
    rw [this, e, hsix]
    ring
  have h8 : 2 / 3 * (x ^ 8 + y ^ 8) + 1 / 6 * ((x + y) ^ 8 + (x - y) ^ 8) ≤
      10 / 3 * (h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2)) ^ 4 := by
    have a1 := pow_eight_add_le x y
    have a2 := pow_eight_add_le (x + y) (x - y)
    have q1 : x ^ 2 + y ^ 2 = h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) := by simp only [x, y]; ring
    have q2 : (x + y) ^ 2 + (x - y) ^ 2 = 2 * (h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2)) := by
      rw [← q1]; ring
    rw [q1] at a1
    rw [q2] at a2
    nlinarith [a1, a2]
  have hlo : -(h ^ 2 * (h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048)) ≤ h ^ 2 * F := by
    rw [eF]
    have : h ^ 2 * (h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048) =
        10 / 3 * (h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2)) ^ 4 / 20160 := by ring
    rw [this]
    linarith [c1.1, c2.1, c3.1, c4.1]
  have hhi : h ^ 2 * F ≤ 0 := by rw [eF]; linarith [c1.2, c2.2, c3.2, c4.2]
  rw [abs_le]
  constructor
  · have : h ^ 2 * (-(h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048)) ≤ h ^ 2 * F := by linarith
    exact le_of_mul_le_mul_left this hh2
  · have h0 : 0 ≤ h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048 := by positivity
    have : F ≤ 0 := nonpos_of_mul_nonpos_right (by linarith) hh2
    linarith

/-- **`prop:nine-point-family-rotation`.** For `h > 0`, with `r² = ω₁² + ω₂²`:
`P_6(r cos φ, r sin φ) = r⁶(1 + ½ sin² 2φ)`; `0 ≤ D_9 - r² + h²r⁴/12 ≤ h⁴P_6/360`;
`|D_9 - r² + h²r⁴/12 - h⁴P_6/360| ≤ h⁶r⁸/6048`; the `h⁴` term `P_6` is not a function of `r`;
`|D_9(ω) - D_9(ω')| ≤ h⁴r⁶/240` when `|ω| = |ω'| = r`; and
`D_9(r(e₁ + e₂)/√2) - D_9(re₁) ≥ h⁴r⁶/720 - h⁶r⁸/3024`. -/
theorem nine_point_family_rotation {h : ℝ} (hh : 0 < h) :
    (∀ r φ : ℝ, sexticP6 ![r * Real.cos φ, r * Real.sin φ] =
        r ^ 6 * (1 + Real.sin (2 * φ) ^ 2 / 2)) ∧
      (∀ ω : Fin 2 → ℝ,
        0 ≤ ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 ∧
        ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 ≤
          h ^ 4 / 360 * sexticP6 ω) ∧
      (∀ ω : Fin 2 → ℝ,
        |ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 -
          h ^ 4 / 360 * sexticP6 ω| ≤ h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048) ∧
      (¬ ∃ f : ℝ → ℝ, ∀ ω : Fin 2 → ℝ, sexticP6 ω = f (ω 0 ^ 2 + ω 1 ^ 2)) ∧
      (∀ ω ω' : Fin 2 → ℝ, ω 0 ^ 2 + ω 1 ^ 2 = ω' 0 ^ 2 + ω' 1 ^ 2 →
        |ninePointSymbol h ω - ninePointSymbol h ω'| ≤ h ^ 4 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 / 240) ∧
      ∀ r : ℝ, 0 ≤ r →
        h ^ 4 * r ^ 6 / 720 - h ^ 6 * r ^ 8 / 3024 ≤
          ninePointSymbol h ![r / Real.sqrt 2, r / Real.sqrt 2] - ninePointSymbol h ![r, 0] := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨fun r φ => ?_, ninePoint_remainder_bounds hh, ninePoint_remainder_fine hh,
    ?_, fun ω ω' hr => ?_, fun r _ => ?_⟩
  · simp only [sexticP6, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [Real.sin_two_mul]
    have hsc := Real.sin_sq_add_cos_sq φ
    linear_combination r ^ 6 * ((Real.sin φ ^ 2 + Real.cos φ ^ 2) ^ 2 +
      (Real.sin φ ^ 2 + Real.cos φ ^ 2) + 1 + 2 * Real.cos φ ^ 2 * Real.sin φ ^ 2) * hsc
  · rintro ⟨f, hf⟩
    have h1 := hf ![1, 1]
    have h2 := hf ![Real.sqrt 2, 0]
    simp only [sexticP6, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2
    have h6 : Real.sqrt 2 ^ 6 = 8 := by
      rw [show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring, hs2]; norm_num
    have h4 : Real.sqrt 2 ^ 4 = 4 := by
      rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, hs2]; norm_num
    rw [hs2] at h2
    norm_num at h1 h2
    rw [h6] at h2
    linarith
  · obtain ⟨a1, a2⟩ := ninePoint_remainder_bounds hh ω
    obtain ⟨b1, b2⟩ := ninePoint_remainder_bounds hh ω'
    have p1 := sexticP6_le ω
    have p2 := sexticP6_le ω'
    have p1' : 0 ≤ sexticP6 ω := by unfold sexticP6; positivity
    have p2' : 0 ≤ sexticP6 ω' := by unfold sexticP6; positivity
    rw [← hr] at b1 b2 p2
    have h4 : 0 ≤ h ^ 4 := by positivity
    have q1 : h ^ 4 / 360 * sexticP6 ω ≤ h ^ 4 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 / 240 := by
      have := mul_le_mul_of_nonneg_left p1 h4; linarith
    have q2 : h ^ 4 / 360 * sexticP6 ω' ≤ h ^ 4 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 / 240 := by
      have := mul_le_mul_of_nonneg_left p2 h4; linarith
    rw [abs_le]
    constructor <;> linarith
  · have f1 := ninePoint_remainder_fine hh ![r / Real.sqrt 2, r / Real.sqrt 2]
    have f2 := ninePoint_remainder_fine hh ![r, 0]
    simp only [sexticP6, Matrix.cons_val_zero, Matrix.cons_val_one] at f1 f2
    have q : (r / Real.sqrt 2) ^ 2 = r ^ 2 / 2 := by rw [div_pow, hs2]
    have e4 : (r / Real.sqrt 2) ^ 4 = (r ^ 2 / 2) ^ 2 := by rw [← q]; ring
    have e6 : (r / Real.sqrt 2) ^ 6 = (r ^ 2 / 2) ^ 3 := by rw [← q]; ring
    rw [e4, e6, q] at f1
    rw [abs_le] at f1 f2
    obtain ⟨f1l, f1u⟩ := f1
    obtain ⟨f2l, f2u⟩ := f2
    nlinarith [f1l, f1u, f2l, f2u]

end Pyramids
