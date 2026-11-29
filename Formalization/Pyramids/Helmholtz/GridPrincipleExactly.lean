/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.GridPrincipleNine

/-!
# The principle on every finite symmetric neighbourhood

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, the second sentences of
`prop:grid-implicit-euler-principle-five` and `prop:grid-implicit-euler-principle-nine` (review
round 3 of the computation paper, 2026-11-28, A1).

For a finite symmetric `𝒩 ⊂ ℤ² ∖ {0}`, the five-point kernel has the principle on `𝒩` exactly
when `𝒩 ⊇ 𝒩_4`, and the nine-point kernel exactly when `𝒩 ⊇ 𝒩_8`. One direction is the
monotonicity of the principle in `𝒩`. For the other, the "only if" direction of
`prop:grid-implicit-euler-principle`, tested at the origin with the indicator of `{-m}`, shows
that the summable inverse vanishes off `𝒩 ∪ {0}`
(`grid_implicit_euler_principle_support`); the inverses `k_5` and `k_9` are nonzero on `𝒩_4` and
`𝒩_8`.
-/

namespace Pyramids

open AffineHemigroup

/-- **The inverse vanishes off `𝒩 ∪ {0}`.** If a real symmetric summable kernel `κ` of mass one,
with summable convolution inverse `k`, has the signed principle on a finite symmetric
`𝒩 ⊂ ℤ^d ∖ {0}`, then every `m ≠ 0` with `k m ≠ 0` lies in `𝒩`. -/
theorem grid_implicit_euler_principle_support {d : ℕ} (N : Finset (Zd d))
    (h0 : (0 : Zd d) ∉ N) (hNsymm : ∀ n ∈ N, -n ∈ N) (κ k : Zd d → ℝ) (hκ : IsSignedKernel κ)
    (hk : Summable k) (hinv : kconv κ k = deltaZ)
    (hP : HasGridImplicitEulerPrinciple (N : Set (Zd d)) κ) :
    ∀ m : Zd d, m ≠ 0 → k m ≠ 0 → m ∈ N := by
  obtain ⟨r, -, hL⟩ := (grid_implicit_euler_principle N h0 hNsymm κ k hκ hk hinv).1 hP
  intro m hm0 hkm
  by_contra hmN
  have hnegN : ∀ n ∈ N, n ≠ -m := fun n hn hnm => by
    subst hnm
    exact hmN (by simpa using hNsymm _ hn)
  set u : Zd d → ℝ := fun y => if y = -m then 1 else 0 with hu
  have hub : ∃ C : ℝ, ∀ n, |u n| ≤ C := ⟨1, fun n => by
    simp only [hu]
    split_ifs <;> simp⟩
  have h := hL u hub 0
  have hlhs : kconv k u 0 = k m := by
    unfold kconv
    rw [tsum_eq_single m]
    · simp [hu]
    · intro j hj
      simp [hu, hj]
  have hu0 : u 0 = 0 := by simp [hu, hm0]
  have hs : ∑ n ∈ N, r n * (u (0 + n) - u 0) = 0 :=
    Finset.sum_eq_zero fun n hn => by simp [hu, hnegN n hn, hm0]
  rw [hlhs, hs, hu0, sub_zero] at h
  exact hkm h

/-! ## The five-point kernel -/

/-- **The kernel `k_5 = (1 + 4ν_h)δ₀ - ν_h ∑_{n ∈ 𝒩_4} δ_n` of `1 - t²Δ_h`** at `d = 2`,
`ν_h = t²/h²`. -/
noncomputable def fivePointOpKernel (h t : ℝ) (m : Zd 2) : ℝ :=
  (1 + 4 * (t ^ 2 / h ^ 2)) * deltaZ (m - 0) + -(t ^ 2 / h ^ 2) * deltaZ (m - zbasis 0) +
    -(t ^ 2 / h ^ 2) * deltaZ (m - -zbasis 0) + -(t ^ 2 / h ^ 2) * deltaZ (m - zbasis 1) +
    -(t ^ 2 / h ^ 2) * deltaZ (m - -zbasis 1)

theorem kconv_fivePointOpKernel (h t : ℝ) (u : Zd 2 → ℝ) (n : Zd 2) :
    kconv (fivePointOpKernel h t) u n =
      (1 + 4 * (t ^ 2 / h ^ 2)) * u n - t ^ 2 / h ^ 2 * (u (n + zbasis 0) + u (n - zbasis 0) +
        u (n + zbasis 1) + u (n - zbasis 1)) := by
  unfold kconv fivePointOpKernel
  exact (hasSum_fivePoint_mul (t ^ 2 / h ^ 2) u n).tsum_eq

theorem summable_fivePointOpKernel (h t : ℝ) : Summable (fivePointOpKernel h t) := by
  have := (hasSum_fivePoint_mul (t ^ 2 / h ^ 2) (fun _ => 1) 0).summable
  simp only [mul_one] at this
  exact this

/-- `κ_t * k_5 = δ₀`. -/
theorem kconv_discreteHelmholtz_fivePointOpKernel {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    kconv (discreteHelmholtz 2 h t) (fivePointOpKernel h t) = deltaZ := by
  funext n
  rw [kconv_comm, kconv_fivePointOpKernel, ← discreteHelmholtz_eqn (d := 2) (by norm_num) hh ht n]
  simp only [gridLap, Fin.sum_univ_two]
  have hh2 : h ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- The five-point kernel `κ_t` at `d = 2` is a real symmetric summable kernel of mass one. -/
theorem isSignedKernel_discreteHelmholtz_two {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    IsSignedKernel (discreteHelmholtz 2 h t) := by
  have hK := isProbKernel_discreteHelmholtz (d := 2) (by norm_num) hh ht
  refine ⟨fun n => ?_, hK.2.1, hK.2.2⟩
  have hε : ∀ i : Fin 2, (fun _ => (-1 : ℤ)) i = 1 ∨ (fun _ => (-1 : ℤ)) i = -1 :=
    fun _ => Or.inr rfl
  have := kappa_invariant (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) hε h t n
  rwa [show gmap (Equiv.refl (Fin 2)) (fun _ => (-1 : ℤ)) n = -n by
    funext i; simp [gmap]] at this

/-- `k_5 = -ν_h` on `𝒩_4`. -/
theorem fivePointOpKernel_axis (h t : ℝ) {m : Zd 2} (hm : m ∈ axisNbrs 2) :
    fivePointOpKernel h t m = -(t ^ 2 / h ^ 2) := by
  simp only [axisNbrs, Set.mem_setOf_eq, Fin.exists_fin_two] at hm
  rcases hm with (rfl | rfl) | (rfl | rfl) <;>
    simp [fivePointOpKernel, deltaZ, zd2_eq_iff]

/-- **`prop:grid-implicit-euler-principle-five`, its second sentence.** For every `h, t > 0` and
every finite symmetric `𝒩 ⊂ ℤ² ∖ {0}`, the five-point kernel `κ_t` has the principle on `𝒩` if
and only if `𝒩 ⊇ 𝒩_4`. -/
theorem grid_implicit_euler_principle_five_iff {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (N : Finset (Zd 2)) (h0 : (0 : Zd 2) ∉ N) (hNsymm : ∀ n ∈ N, -n ∈ N) :
    HasGridImplicitEulerPrinciple (N : Set (Zd 2)) (discreteHelmholtz 2 h t) ↔
      axisNbrs 2 ⊆ (N : Set (Zd 2)) := by
  constructor
  · intro hP m hm
    have hν : 0 < t ^ 2 / h ^ 2 := by positivity
    refine grid_implicit_euler_principle_support N h0 hNsymm _ _
      (isSignedKernel_discreteHelmholtz_two hh ht) (summable_fivePointOpKernel h t)
      (kconv_discreteHelmholtz_fivePointOpKernel hh ht) hP m ?_ ?_
    · rintro rfl
      exact zero_not_mem_nbrs4 (by rw [← Finset.mem_coe, coe_nbrs4]; exact hm)
    · rw [fivePointOpKernel_axis h t hm]
      exact neg_ne_zero.2 hν.ne'
  · intro hsub
    exact (grid_implicit_euler_principle_five hh ht).1.mono hsub

/-! ## The nine-point kernel -/

/-- `k_9 = -(10/3)ν_h σ_9` on `𝒩_8`. -/
theorem ninePointOpKernel_nbrs8 (h t : ℝ) {m : Zd 2} (hm : m ∈ nbrs8F) :
    ninePointOpKernel h t m = -(10 / 3 * (t ^ 2 / h ^ 2)) * ninePointStep m := by
  have hδ : deltaZ m = 0 := by
    rw [deltaZ, if_neg]
    rintro rfl
    exact zero_not_mem_nbrs8F hm
  rw [ninePointOpKernel, hδ]
  ring

/-- `σ_9 > 0` on `𝒩_8`. -/
theorem ninePointStep_pos_nbrs8 {m : Zd 2} (hm : m ∈ nbrs8F) : 0 < ninePointStep m := by
  rw [ninePointStep_coord]
  simp only [nbrs8F, Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [nineCoord, Pi.neg_apply, Pi.add_apply, Pi.sub_apply]

/-- **`prop:grid-implicit-euler-principle-nine`, its second sentence.** For every `h, t > 0` and
every finite symmetric `𝒩 ⊂ ℤ² ∖ {0}`, the nine-point kernel `κ^9_t` has the principle on `𝒩` if
and only if `𝒩 ⊇ 𝒩_8`. -/
theorem grid_implicit_euler_principle_nine_iff {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (N : Finset (Zd 2)) (h0 : (0 : Zd 2) ∉ N) (hNsymm : ∀ n ∈ N, -n ∈ N) :
    HasGridImplicitEulerPrinciple (N : Set (Zd 2)) (ninePointHelmholtz h t) ↔
      nbrs8 ⊆ (N : Set (Zd 2)) := by
  constructor
  · intro hP m hm
    rw [← coe_nbrs8F, Finset.mem_coe] at hm
    have hK := isProbKernel_ninePointHelmholtz hh ht
    have ha : 0 < 10 / 3 * (t ^ 2 / h ^ 2) := by positivity
    refine grid_implicit_euler_principle_support N h0 hNsymm _ _
      ⟨ninePointHelmholtz_neg h t, hK.2.1, hK.2.2⟩ (summable_ninePointOpKernel h t)
      (kconv_ninePointHelmholtz_opKernel hh ht) hP m ?_ ?_
    · rintro rfl
      exact zero_not_mem_nbrs8F hm
    · rw [ninePointOpKernel_nbrs8 h t hm]
      exact mul_ne_zero (neg_ne_zero.2 ha.ne') (ninePointStep_pos_nbrs8 hm).ne'
  · intro hsub
    exact (grid_implicit_euler_principle_nine hh ht).mono hsub

end Pyramids
