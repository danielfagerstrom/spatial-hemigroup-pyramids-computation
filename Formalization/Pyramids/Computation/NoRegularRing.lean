/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Mathlib.NumberTheory.Niven
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# `lem:no-regular-ring`: no regular polygon on the square lattice but the square

Blueprint: `blueprint/src/parts/07-computation.tex`, `lem:no-regular-ring`. Phase 5, wave 1b.

The vertices `c + wζ^j` and the centre `c` lie in `ℤ[i]`, so `w` and `wζ` do, and `ζ = wζ/w` has
rational real and imaginary parts: `cos(2π/N)` and `sin(2π/N)` are rational. Niven's theorem
(Mathlib's `niven_angle_eq`, `niven_sin`) leaves `2π/N ∈ {π/3, π/2, 2π/3}` for `N ≥ 3`, and the
first and last have `sin = √3/2`, which is not among Niven's values. So `2π/N = π/2`, `N = 4`. The
route replaces the printed one through the degree of the cyclotomic field by Niven's theorem, which
is the same algebraic-integer argument specialized to `2cos(2π/N)`.
-/

open Real

namespace Pyramids

/-- **`lem:no-regular-ring`.** A regular `N`-gon, `N ≥ 3`, with centre `c` and vertices
`c + wζ^j` (`ζ = e^{2πi/N}`, `w ≠ 0`, `j < N`), all in `ℤ² = ℤ[i] ⊂ ℂ`, has `N = 4`. -/
theorem no_regular_ring {N : ℕ} (hN : 3 ≤ N) {c w : ℂ} (hw : w ≠ 0)
    (hc : ∃ a b : ℤ, c = a + b * Complex.I)
    (hv : ∀ j : ℕ, j < N → ∃ a b : ℤ,
      c + w * Complex.exp (2 * Real.pi * Complex.I * j / N) = a + b * Complex.I) :
    N = 4 := by
  obtain ⟨a, b, rfl⟩ := hc
  obtain ⟨a0, b0, h0⟩ := hv 0 (by omega)
  obtain ⟨a1, b1, h1⟩ := hv 1 (by omega)
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  set θ : ℝ := 2 * π / N with hθ
  have hexp : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / N) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [show 2 * (π : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / N = (θ : ℂ) * Complex.I by
      rw [hθ]; push_cast; ring]
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at h0
  rw [hexp] at h1
  have hcq0 : ∃ C, C = Real.cos θ := ⟨_, rfl⟩
  have hsq0 : ∃ S, S = Real.sin θ := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ := hcq0
  obtain ⟨S, hS⟩ := hsq0
  rw [← hC, ← hS] at h1
  -- `w = u + v i` with `u, v` integers
  set u : ℤ := a0 - a
  set v : ℤ := b0 - b
  have hwuv : w = (u : ℂ) + (v : ℂ) * Complex.I := by
    simp only [u, v]; push_cast; linear_combination h0
  set u1 : ℤ := a1 - a
  set v1 : ℤ := b1 - b
  have hw1 : w * ((C : ℂ) + (S : ℂ) * Complex.I) =
      (u1 : ℂ) + (v1 : ℂ) * Complex.I := by
    simp only [u1, v1]; push_cast; linear_combination h1
  rw [hwuv] at hw1
  have hre := congrArg Complex.re hw1
  have him := congrArg Complex.im hw1
  simp only [Complex.mul_re, Complex.add_re, Complex.intCast_re, Complex.I_re, mul_zero,
    Complex.intCast_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.ofReal_re,
    Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_add] at hre him
  -- `u cos - v sin = u1`, `u sin + v cos = v1`
  have hnorm : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 ≠ 0 := by
    intro h
    have hu : (u : ℝ) = 0 := by nlinarith [sq_nonneg (u : ℝ), sq_nonneg (v : ℝ)]
    have hv' : (v : ℝ) = 0 := by nlinarith [sq_nonneg (u : ℝ), sq_nonneg (v : ℝ)]
    apply hw
    rw [hwuv]
    have : (u : ℂ) = 0 := by exact_mod_cast hu
    have : (v : ℂ) = 0 := by exact_mod_cast hv'
    simp [*]
  have hcos : C = ((u * u1 + v * v1 : ℤ) : ℝ) / ((u ^ 2 + v ^ 2 : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination (u : ℝ) * hre + (v : ℝ) * him
  have hsin : S = ((u * v1 - v * u1 : ℤ) : ℝ) / ((u ^ 2 + v ^ 2 : ℤ) : ℝ) := by
    push_cast
    field_simp
    linear_combination (u : ℝ) * him - (v : ℝ) * hre
  have hcq : ∃ q : ℚ, Real.cos θ = q :=
    ⟨((u * u1 + v * v1 : ℤ) : ℚ) / ((u ^ 2 + v ^ 2 : ℤ) : ℚ), by rw [← hC, hcos]; push_cast; rfl⟩
  have hsq : ∃ q : ℚ, Real.sin θ = q :=
    ⟨((u * v1 - v * u1 : ℤ) : ℚ) / ((u ^ 2 + v ^ 2 : ℤ) : ℚ), by rw [← hS, hsin]; push_cast; rfl⟩
  have hθr : ∃ r : ℚ, θ = r * π := ⟨2 / N, by rw [hθ]; push_cast; ring⟩
  have hNpos : (0 : ℝ) < N := by positivity
  have hbnd : θ ∈ Set.Icc 0 π := by
    constructor
    · positivity
    · rw [hθ, div_le_iff₀ hNpos]
      have : (3 : ℝ) ≤ N := by exact_mod_cast hN
      nlinarith [pi_pos]
  have key := niven_angle_eq hθr hcq hbnd
  have sq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsin3 : ∀ s : ℝ, s = Real.sqrt 3 / 2 → s ∈ ({-1, -1 / 2, 0, 1 / 2, 1} : Set ℝ) → False := by
    intro s hs hmem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h | h <;> rw [hs] at h <;> nlinarith [sq3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at key
  rcases key with h | h | h | h | h
  · exfalso; rw [hθ] at h; have := div_pos (by positivity : (0 : ℝ) < 2 * π) hNpos; linarith
  · exfalso
    exact hsin3 _ (by rw [h, Real.sin_pi_div_three]) (niven_sin hθr hsq)
  · rw [hθ] at h
    have : (N : ℝ) = 4 := by
      field_simp at h
      nlinarith [pi_pos]
    exact_mod_cast this
  · exfalso
    have : Real.sin θ = Real.sqrt 3 / 2 := by
      rw [h, show π * (2 / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    exact hsin3 _ this (niven_sin hθr hsq)
  · exfalso
    rw [hθ] at h
    have : (N : ℝ) = 2 := by
      field_simp at h
      nlinarith [pi_pos]
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN
    linarith

end Pyramids
