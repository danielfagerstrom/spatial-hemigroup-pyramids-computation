/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.GridPrincipleNine

/-!
# `prop:grid-implicit-euler-principle-nine-axis`: no principle on the axis neighbours

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:grid-implicit-euler-principle-nine-axis`.
Phase 5, wave 1g.

The witness `u` is finitely supported, so `f := u - t²Δ_9u = k_9 * u` is bounded, and
`κ^9_t * f = (κ^9_t * k_9) * u = u` (`kconv_assoc_bdd`). The origin is a strict `𝒩_4`-maximum of
`u`, and `f(0) = -(ν_h/6)(4 - 16ε) < 0 = u(0)`, against the principle; the failure of the principle
is the case `ε = 1/8`.
-/

namespace Pyramids

open AffineHemigroup

/-- The witness in coordinates. -/
theorem nineAxisWitness_coord (ε : ℝ) (n : Zd 2) :
    nineAxisWitness ε n =
      -ε * (if ((n 0 = 1 ∨ n 0 = -1) ∧ n 1 = 0) ∨ (n 0 = 0 ∧ (n 1 = 1 ∨ n 1 = -1)) then 1 else 0) +
        (if (n 0 = 1 ∨ n 0 = -1) ∧ (n 1 = 1 ∨ n 1 = -1) then 1 else 0) := by
  simp only [nineAxisWitness, Set.indicator_apply, axisNbrs, diagNbrs, Set.mem_setOf_eq,
    Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff, zd2_eq_iff, Pi.neg_apply,
    Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

theorem nineAxisWitness_bdd (ε : ℝ) : ∃ C : ℝ, ∀ n, |nineAxisWitness ε n| ≤ C := by
  refine ⟨|ε| + 1, fun n => ?_⟩
  rw [nineAxisWitness_coord]
  split_ifs <;> norm_num [abs_neg] <;>
    linarith [abs_nonneg ε, abs_add_le (-ε) 1, abs_neg ε, abs_one (α := ℝ)]

/-- **`prop:grid-implicit-euler-principle-nine-axis`.** For every `h, t > 0`, `κ^9_t` does not
have the principle on `𝒩_4`. Explicitly, for `0 < ε < 1/4`, the witness `u` and
`f := u - t²Δ_9u`: `f` is bounded, `u = κ^9_t * f`, the origin is a strict `𝒩_4`-maximum of `u`,
`u(0) = 0`, and `f(0) = -(ν_h/6)(4 - 16ε) < 0`. -/
theorem grid_implicit_euler_principle_nine_axis {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    ¬ HasGridImplicitEulerPrinciple (axisNbrs 2) (ninePointHelmholtz h t) ∧
      ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
        (∃ C : ℝ, ∀ n, |nineAxisWitness ε n - t ^ 2 * ninePointLap h (nineAxisWitness ε) n| ≤ C) ∧
        kconv (ninePointHelmholtz h t)
            (fun n => nineAxisWitness ε n - t ^ 2 * ninePointLap h (nineAxisWitness ε) n) =
          nineAxisWitness ε ∧
        (∀ y ∈ axisNbrs 2, nineAxisWitness ε (0 + y) < nineAxisWitness ε 0) ∧
        nineAxisWitness ε 0 = 0 ∧
        nineAxisWitness ε 0 - t ^ 2 * ninePointLap h (nineAxisWitness ε) 0 =
          -(t ^ 2 / h ^ 2 / 6 * (4 - 16 * ε)) ∧
        nineAxisWitness ε 0 - t ^ 2 * ninePointLap h (nineAxisWitness ε) 0 < 0 := by
  have hK := isProbKernel_ninePointHelmholtz hh ht
  have main : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 →
      (∃ C : ℝ, ∀ n, |nineAxisWitness ε n - t ^ 2 * ninePointLap h (nineAxisWitness ε) n| ≤ C) ∧
        kconv (ninePointHelmholtz h t)
            (fun n => nineAxisWitness ε n - t ^ 2 * ninePointLap h (nineAxisWitness ε) n) =
          nineAxisWitness ε ∧
        (∀ y ∈ axisNbrs 2, nineAxisWitness ε (0 + y) < nineAxisWitness ε 0) ∧
        nineAxisWitness ε 0 = 0 ∧
        nineAxisWitness ε 0 - t ^ 2 * ninePointLap h (nineAxisWitness ε) 0 =
          -(t ^ 2 / h ^ 2 / 6 * (4 - 16 * ε)) ∧
        nineAxisWitness ε 0 - t ^ 2 * ninePointLap h (nineAxisWitness ε) 0 < 0 := by
    intro ε hε0 hε1
    have hf : (fun n => nineAxisWitness ε n - t ^ 2 * ninePointLap h (nineAxisWitness ε) n) =
        kconv (ninePointOpKernel h t) (nineAxisWitness ε) := by
      funext n
      rw [kconv_ninePointOpKernel hh]
    have h0 : nineAxisWitness ε 0 = 0 := by
      rw [nineAxisWitness_coord]
      norm_num
    have hf0 : nineAxisWitness ε 0 - t ^ 2 * ninePointLap h (nineAxisWitness ε) 0 =
        -(t ^ 2 / h ^ 2 / 6 * (4 - 16 * ε)) := by
      simp only [ninePointLap, Fin.sum_univ_two, nineAxisWitness_coord, zero_add, zero_sub,
        Pi.neg_apply, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, zbasis00, zbasis01, zbasis10,
        zbasis11]
      norm_num
      field_simp
      ring
    refine ⟨?_, ?_, ?_, h0, hf0, ?_⟩
    · obtain ⟨C, hC⟩ := kconv_bdd (summable_ninePointOpKernel h t) (nineAxisWitness_bdd ε)
      refine ⟨C, fun n => ?_⟩
      have := hC n
      rw [← hf] at this
      exact this
    · rw [hf, ← kconv_assoc_bdd hK.2.1 (summable_ninePointOpKernel h t) (nineAxisWitness_bdd ε),
        kconv_ninePointHelmholtz_opKernel hh ht, kconv_deltaZ_left]
    · rintro y ⟨i, hy | hy⟩ <;> fin_cases i <;> subst hy <;>
        simp only [h0, zero_add, nineAxisWitness_coord, Pi.neg_apply, zbasis00, zbasis01, zbasis10,
          zbasis11, Fin.zero_eta, Fin.mk_one] <;> norm_num <;> linarith
    · rw [hf0]
      have : 0 < t ^ 2 / h ^ 2 / 6 * (4 - 16 * ε) := by
        have : 0 < 4 - 16 * ε := by linarith
        positivity
      linarith
  refine ⟨fun hP => ?_, main⟩
  obtain ⟨hfb, hconv, hmax, h0, -, hneg⟩ := main (1 / 8) (by norm_num) (by norm_num)
  have := (hP _ hfb 0).1
  rw [hconv] at this
  have := this fun y hy => (hmax y hy).le
  linarith

end Pyramids
