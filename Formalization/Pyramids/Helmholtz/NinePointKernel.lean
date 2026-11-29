/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.NinePointRotation
import Pyramids.Computation.SymbolBounds

/-!
# `prop:nine-point-family-kernel`: the nine-point kernel is rotation covariant at order `ρ⁴`

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:nine-point-family-kernel`. Phase 5,
wave 1g.

On the Nyquist disc `D_9(ω) ≥ β₀|ω|²`, `β₀ = 8/(3π²)`: by the second form of
`lem:nine-point-symbol`, `h²D_9 ≥ (2/3)(g(x) + g(y))`, and `g(z) ≥ 4z²/π²` for `|z| ≤ π` (Jordan's
inequality, `gcos_ge_jordan`). The mean value bound for `v ↦ (1 + v)^{-γ}` is algebraic:
`y^γ - x^γ ≤ γy^{γ-1}(y - x)` for `0 ≤ x ≤ y` gives
`|(1 + A)^{-γ} - (1 + B)^{-γ}| ≤ γ|A - B|(1 + c)^{-γ-1}` for `A, B ≥ c ≥ 0`. With
`|D_9(ω) - D_9(ω')| ≤ h⁴r⁶/240` (`prop:nine-point-family-rotation`) this is the display; the
uniform forms bound `η⁶/(1 + β₀η²)^{γ+1}`.
-/

namespace Pyramids

/-- **The lower bound of `D_9` on the Nyquist disc**: `D_9(ω) ≥ β₀|ω|²`, `β₀ = 8/(3π²)`. -/
theorem ninePointSymbol_ge {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ)
    (hnyq : Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) ≤ Real.pi / h) :
    8 / (3 * Real.pi ^ 2) * (ω 0 ^ 2 + ω 1 ^ 2) ≤ ninePointSymbol h ω := by
  have hD := (nine_point_symbol hh ω).2.1
  have hx : ∀ i : Fin 2, |h * ω i| ≤ Real.pi := by
    intro i
    have h1 : |ω i| ≤ Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      apply Real.sqrt_le_sqrt
      fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, le_add_iff_nonneg_right,
          le_add_iff_nonneg_left] <;> positivity
    rw [abs_mul, abs_of_pos hh]
    calc h * |ω i| ≤ h * (Real.pi / h) := mul_le_mul_of_nonneg_left (h1.trans hnyq) hh.le
      _ = Real.pi := by field_simp
  have j0 := gcos_ge_jordan (hx 0)
  have j1 := gcos_ge_jordan (hx 1)
  have g1 := gcos_nonneg (h * ω 0 + h * ω 1)
  have g2 := gcos_nonneg (h * ω 0 - h * ω 1)
  have hh2 : 0 < h ^ 2 := by positivity
  have key : h ^ 2 * (8 / (3 * Real.pi ^ 2) * (ω 0 ^ 2 + ω 1 ^ 2)) ≤
      h ^ 2 * ninePointSymbol h ω := by
    rw [hD]
    have e : h ^ 2 * (8 / (3 * Real.pi ^ 2) * (ω 0 ^ 2 + ω 1 ^ 2)) =
        2 / 3 * (4 / Real.pi ^ 2 * (h * ω 0) ^ 2 + 4 / Real.pi ^ 2 * (h * ω 1) ^ 2) := by
      have : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
      ring
    rw [e]
    nlinarith
  exact le_of_mul_le_mul_left key hh2

/-- `y^{m+1} - x^{m+1} ≤ (m+1)y^m(y - x)` for `0 ≤ x ≤ y`. -/
theorem pow_succ_sub_pow_succ_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (m : ℕ) :
    y ^ (m + 1) - x ^ (m + 1) ≤ (m + 1) * y ^ m * (y - x) := by
  induction m with
  | zero => simp
  | succ n ih =>
    have hy : 0 ≤ y := hx.trans hxy
    have hxn : x ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ hx hxy _
    have e : y ^ (n + 1 + 1) - x ^ (n + 1 + 1) =
        y * (y ^ (n + 1) - x ^ (n + 1)) + x ^ (n + 1) * (y - x) := by ring
    rw [e]
    have h1 : y * (y ^ (n + 1) - x ^ (n + 1)) ≤ y * ((n + 1) * y ^ n * (y - x)) :=
      mul_le_mul_of_nonneg_left ih hy
    have h2 : x ^ (n + 1) * (y - x) ≤ y ^ (n + 1) * (y - x) :=
      mul_le_mul_of_nonneg_right hxn (by linarith)
    push_cast
    have : y * ((n + 1) * y ^ n * (y - x)) = (n + 1) * y ^ (n + 1) * (y - x) := by ring
    nlinarith

/-- **The mean value bound for `v ↦ (1 + v)^{-γ}`**: for `0 ≤ c ≤ A, B`,
`|(1 + A)^{-γ} - (1 + B)^{-γ}| ≤ γ|A - B|(1 + c)^{-γ-1}`. -/
theorem abs_inv_pow_sub_le {c A B : ℝ} (hc : 0 ≤ c) (hA : c ≤ A) (hB : c ≤ B) (m : ℕ) :
    |((1 + A) ^ (m + 1))⁻¹ - ((1 + B) ^ (m + 1))⁻¹| ≤
      (m + 1) * |A - B| / (1 + c) ^ (m + 2) := by
  -- the case `A ≤ B`
  have key : ∀ A B : ℝ, c ≤ A → A ≤ B →
      |((1 + A) ^ (m + 1))⁻¹ - ((1 + B) ^ (m + 1))⁻¹| ≤
        (m + 1) * |A - B| / (1 + c) ^ (m + 2) := by
    intro A B hA hAB
    set x := 1 + A
    set y := 1 + B
    have hc1 : 0 < 1 + c := by linarith
    have hx : 0 < x := by linarith
    have hxy : x ≤ y := by linarith
    have hy : 0 < y := by linarith
    have hxm : 0 < x ^ (m + 1) := by positivity
    have hym : 0 < y ^ (m + 1) := by positivity
    have hle : (y ^ (m + 1))⁻¹ ≤ (x ^ (m + 1))⁻¹ :=
      inv_anti₀ hxm (pow_le_pow_left₀ hx.le hxy _)
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), neg_sub]
    have e : (x ^ (m + 1))⁻¹ - (y ^ (m + 1))⁻¹ =
        (y ^ (m + 1) - x ^ (m + 1)) / (x ^ (m + 1) * y ^ (m + 1)) := by
      field_simp
    rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
    have p1 := pow_succ_sub_pow_succ_le hx.le hxy m
    have hBA : B - A = y - x := by simp only [x, y]; ring
    rw [hBA]
    have p2 : (1 + c) ^ (m + 2) ≤ x ^ (m + 1) * y := by
      rw [pow_succ]
      exact mul_le_mul (pow_le_pow_left₀ hc1.le (by linarith) _) (by linarith) hc1.le hxm.le
    have hyx : 0 ≤ y - x := by linarith
    have hp : 0 ≤ y ^ (m + 1) - x ^ (m + 1) := by
      have := pow_le_pow_left₀ hx.le hxy (m + 1)
      linarith
    calc (y ^ (m + 1) - x ^ (m + 1)) * (1 + c) ^ (m + 2)
        ≤ ((m + 1) * y ^ m * (y - x)) * (x ^ (m + 1) * y) :=
          mul_le_mul p1 p2 (by positivity) (by positivity)
      _ = (m + 1) * (y - x) * (x ^ (m + 1) * y ^ (m + 1)) := by ring
  rcases le_total A B with h | h
  · exact key A B hA h
  · rw [abs_sub_comm, abs_sub_comm A B]
    exact key B A hB h

/-- **`prop:nine-point-family-kernel`.** For `h, t > 0`, an integer `γ ≥ 1`, and
`|ω| = |ω'| = r ≤ π/h`, with `η = tr`, `ρ = h/t`, `β₀ = 8/(3π²)`:
`|(1 + t²D_9(ω))^{-γ} - (1 + t²D_9(ω'))^{-γ}| ≤ γρ⁴η⁶/(240(1 + β₀η²)^{γ+1})`; at most
`γρ⁴/(240β₀³)` when `γ ≥ 2`, and at most `π²ρ²/(240β₀²)` when `γ = 1`. -/
theorem nine_point_family_kernel {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {γ : ℕ} (hγ : 1 ≤ γ)
    (ω ω' : Fin 2 → ℝ) (hr : ω 0 ^ 2 + ω 1 ^ 2 = ω' 0 ^ 2 + ω' 1 ^ 2)
    (hnyq : Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) ≤ Real.pi / h) :
    |((1 + t ^ 2 * ninePointSymbol h ω) ^ γ)⁻¹ - ((1 + t ^ 2 * ninePointSymbol h ω') ^ γ)⁻¹| ≤
        γ * (h / t) ^ 4 * (t * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2)) ^ 6 /
          (240 * (1 + 8 / (3 * Real.pi ^ 2) * (t * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2)) ^ 2) ^ (γ + 1)) ∧
      (2 ≤ γ →
        |((1 + t ^ 2 * ninePointSymbol h ω) ^ γ)⁻¹ - ((1 + t ^ 2 * ninePointSymbol h ω') ^ γ)⁻¹| ≤
          γ * (h / t) ^ 4 / (240 * (8 / (3 * Real.pi ^ 2)) ^ 3)) ∧
      (γ = 1 →
        |((1 + t ^ 2 * ninePointSymbol h ω) ^ γ)⁻¹ - ((1 + t ^ 2 * ninePointSymbol h ω') ^ γ)⁻¹| ≤
          Real.pi ^ 2 * (h / t) ^ 2 / (240 * (8 / (3 * Real.pi ^ 2)) ^ 2)) := by
  set R := ω 0 ^ 2 + ω 1 ^ 2 with hR
  set η := t * Real.sqrt R with hη
  set β₀ := 8 / (3 * Real.pi ^ 2) with hβ₀
  set ρ := h / t with hρ
  have hpi := Real.pi_pos
  have hβ0 : 0 < β₀ := by positivity
  have hR0 : 0 ≤ R := by positivity
  have hη2 : η ^ 2 = t ^ 2 * R := by rw [hη, mul_pow, Real.sq_sqrt hR0]
  have hη6 : η ^ 6 = t ^ 6 * R ^ 3 := by
    rw [show η ^ 6 = (η ^ 2) ^ 3 by ring, hη2]; ring
  have hnyq' : Real.sqrt (ω' 0 ^ 2 + ω' 1 ^ 2) ≤ Real.pi / h := by rw [← hr]; exact hnyq
  -- both arguments are at least `β₀η²`
  have hA : β₀ * η ^ 2 ≤ t ^ 2 * ninePointSymbol h ω := by
    rw [hη2]
    have := ninePointSymbol_ge hh ω hnyq
    have ht2 : 0 ≤ t ^ 2 := by positivity
    nlinarith
  have hB : β₀ * η ^ 2 ≤ t ^ 2 * ninePointSymbol h ω' := by
    rw [hη2]
    have := ninePointSymbol_ge hh ω' hnyq'
    rw [← hr] at this
    have ht2 : 0 ≤ t ^ 2 := by positivity
    nlinarith
  -- the difference of the arguments
  have hdiff : |t ^ 2 * ninePointSymbol h ω - t ^ 2 * ninePointSymbol h ω'| ≤
      ρ ^ 4 * η ^ 6 / 240 := by
    have := ((nine_point_family_rotation hh).2.2.2.2.1 ω ω' hr)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have e : ρ ^ 4 * η ^ 6 / 240 = t ^ 2 * (h ^ 4 * R ^ 3 / 240) := by
      rw [hη6, hρ]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, γ = m + 1 := ⟨γ - 1, by omega⟩
  have hX0 : 0 < (1 + β₀ * η ^ 2) := by positivity
  have hmain := abs_inv_pow_sub_le (by positivity) hA hB m
  have ha : |((1 + t ^ 2 * ninePointSymbol h ω) ^ (m + 1))⁻¹ -
      ((1 + t ^ 2 * ninePointSymbol h ω') ^ (m + 1))⁻¹| ≤
      ((m + 1 : ℕ) : ℝ) * ρ ^ 4 * η ^ 6 / (240 * (1 + β₀ * η ^ 2) ^ (m + 1 + 1)) := by
    refine hmain.trans ?_
    rw [show m + 1 + 1 = m + 2 by ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    have hm : (0 : ℝ) ≤ m + 1 := by positivity
    have := mul_le_mul_of_nonneg_left hdiff hm
    have hX : 0 < (1 + β₀ * η ^ 2) ^ (m + 2) := by positivity
    nlinarith
  refine ⟨ha, fun h2 => ha.trans ?_, fun h1 => ha.trans ?_⟩
  · -- `γ ≥ 2`
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hb : β₀ ^ 3 * η ^ 6 ≤ (1 + β₀ * η ^ 2) ^ (m + 1 + 1) := by
      calc β₀ ^ 3 * η ^ 6 = (β₀ * η ^ 2) ^ 3 := by ring
        _ ≤ (1 + β₀ * η ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ ≤ (1 + β₀ * η ^ 2) ^ (m + 1 + 1) :=
          pow_le_pow_right₀ (by nlinarith [sq_nonneg η]) (by omega)
    have hm : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by positivity
    calc _ = ((m + 1 : ℕ) : ℝ) * ρ ^ 4 * 240 * (β₀ ^ 3 * η ^ 6) := by ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * ρ ^ 4 * 240 * (1 + β₀ * η ^ 2) ^ (m + 1 + 1) :=
          mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by ring
  · -- `γ = 1`
    have hm0 : m = 0 := by omega
    subst hm0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    -- `ρ²η² = h²R ≤ π²`
    have hρη : ρ ^ 2 * η ^ 2 ≤ Real.pi ^ 2 := by
      rw [hη2, hρ]
      have hs : Real.sqrt R * h ≤ Real.pi := by
        have := mul_le_mul_of_nonneg_right hnyq hh.le
        rwa [div_mul_cancel₀ _ hh.ne'] at this
      have hs2 : (Real.sqrt R * h) ^ 2 ≤ Real.pi ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs 2
      rw [mul_pow, Real.sq_sqrt hR0] at hs2
      have e : (h / t) ^ 2 * (t ^ 2 * R) = R * h ^ 2 := by field_simp
      rw [e]
      exact hs2
    have hq : β₀ ^ 2 * η ^ 6 ≤ η ^ 2 * (1 + β₀ * η ^ 2) ^ 2 := by
      have : (β₀ * η ^ 2) ^ 2 ≤ (1 + β₀ * η ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have := mul_le_mul_of_nonneg_left this (sq_nonneg η)
      nlinarith
    calc _ = 240 * ρ ^ 4 * (β₀ ^ 2 * η ^ 6) := by push_cast; ring
      _ ≤ 240 * ρ ^ 4 * (η ^ 2 * (1 + β₀ * η ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 240 * ρ ^ 2 * (1 + β₀ * η ^ 2) ^ 2 * (ρ ^ 2 * η ^ 2) := by ring
      _ ≤ 240 * ρ ^ 2 * (1 + β₀ * η ^ 2) ^ 2 * Real.pi ^ 2 :=
          mul_le_mul_of_nonneg_left hρη (by positivity)
      _ = _ := by push_cast; ring

end Pyramids
