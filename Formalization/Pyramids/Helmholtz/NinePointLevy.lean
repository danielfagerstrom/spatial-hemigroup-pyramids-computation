/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Price.ResolventInstances
import Mathlib.Probability.Independence.Basic

/-!
# `prop:nine-point-family-levy`: the nine-point kernel is a walk at a geometric time

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:nine-point-family-levy`. Wave 3h:
`nine_point_family_levy_walk` and `nine_point_family_levy_compound` moved here from
`PyramidsSkeleton.Ch05Helmholtz`, unchanged in name and conclusion. Dropped on 2026-11-15, a
strengthening: `_walk` no longer takes `0 < h` and `0 < t`, which its proof does not read (the
law of `G` is a hypothesis, and the identity is the series of `κ^9_t` term by term).

## The route

* **Two independent variables on `ℤ^d`.** `{S + X = n}` is the disjoint countable union over
  `m ∈ ℤ^d` of `{S = m} ∩ {X = n - m}`, so `P(S + X = n) = ∑ₘ P(S = m) P(X = n - m)`
  (`prob_add_eq_tsum_mul`), the discrete convolution of the two laws.
* **The walk.** `S_{k+1} = S_k + X_k` with `S_k` a sum over `i < k`, independent of `X_k`
  (`iIndepFun.indepFun_finsetSum_of_notMem`); by induction `P(S_k = n) = σ^{*k}(n)`, the
  `kpow` of the step (`prob_sum_range_eq_kpow`).
* **The geometric time.** `{S_G = n}` is the disjoint union over `k` of `{G = k} ∩ {S_k = n}`,
  and `S_k` is a measurable function of the step sequence, of which `G` is independent; so
  `P(S_G = n) = ∑_k (1-p)p^k σ^{*k}(n) = κ^9_t(n)`.
* **The Lévy measure.** `resolvent_masks_exact_4_nine` identifies the law of `κ^9_t` on `hℤ²`
  with the resolvent mask of the step's law, `p = 10t²/(3h² + 10t²) = ninePointP h t`; the
  data `(0, ν_w)` of `exists_resolventData` give infinite divisibility and the Lévy measure, and
  the compound Poisson identity is the uniqueness of the transform
  (`resolventMask_compoundPoisson`, the argument of `resolvent_masks_exact_1`, without a lattice).
-/

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter ProbabilityTheory
open ScaleSpace (convPow)
open scoped Topology ENNReal

variable {d : ℕ}

/-! ## Sums of independent variables on `ℤ^d` -/

/-- **The law of a sum of two independent `ℤ^d`-valued variables** is the discrete convolution
of their laws. -/
theorem prob_add_eq_tsum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {S X : Ω → Zd d} (hS : Measurable S) (hX : Measurable X) (hi : IndepFun S X P) (n : Zd d) :
    P {ω | S ω + X ω = n} = ∑' m, P {ω | S ω = m} * P {ω | X ω = n - m} := by
  have hset : {ω | S ω + X ω = n} = ⋃ m, {ω | S ω = m} ∩ {ω | X ω = n - m} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      exact ⟨S ω, rfl, by rw [← h]; abel⟩
    · rintro ⟨m, h1, h2⟩
      rw [h1, h2]
      abel
  rw [hset, measure_iUnion]
  · congr 1
    funext m
    exact hi.measure_inter_preimage_eq_mul _ _ (measurableSet_singleton m)
      (measurableSet_singleton _)
  · intro a b hab
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_left.2 fun ω h1 h2 => hab ((h1 : S ω = a).symm.trans h2))
  · intro m
    exact (hS (measurableSet_singleton m)).inter (hX (measurableSet_singleton _))

/-- **The walk with independent steps of law `σ`**: `P(∑_{i < k} X_i = n) = σ^{*k}(n)`. -/
theorem prob_sum_range_eq_kpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Zd d} {σ : Zd d → ℝ} (hXm : ∀ i, Measurable (X i))
    (hX : iIndepFun X P) (hXlaw : ∀ (i : ℕ) (n : Zd d), (P {ω | X i ω = n}).toReal = σ n)
    (k : ℕ) (n : Zd d) :
    (P {ω | ∑ i ∈ Finset.range k, X i ω = n}).toReal = kpow σ k n := by
  induction k generalizing n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, kpow, deltaZ]
    by_cases h : n = 0
    · subst h
      simp
    · have he : {ω : Ω | (0 : Zd d) = n} = ∅ := by
        ext
        simp [Ne.symm h]
      simp [he, h]
  | succ k ih =>
    have hSm : Measurable fun ω => ∑ i ∈ Finset.range k, X i ω :=
      Finset.measurable_sum _ fun i _ => hXm i
    have hind : IndepFun (fun ω => ∑ i ∈ Finset.range k, X i ω) (X k) P := by
      have := hX.indepFun_finsetSum_of_notMem hXm (s := Finset.range k) (i := k) (by simp)
      convert this using 1
      funext ω
      simp [Finset.sum_apply]
    simp only [Finset.sum_range_succ]
    rw [prob_add_eq_tsum_mul hSm (hXm k) hind,
      ENNReal.tsum_toReal_eq fun m => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ih, hXlaw]
    rfl

/-! ## `prop:nine-point-family-levy`, the walk -/

/-- **`prop:nine-point-family-levy`, the walk.** `κ^9_t` is the law of `S_G`, where `S_k` is the
walk with step `σ_9` started at `0` and `G` is independent of it with `P(G = k) = (1-p)p^k`: on
any probability space, for i.i.d. steps `X_i` of law `σ_9` and such a `G`,
`P(∑_{i < G} X_i = n) = κ^9_t(n)`. The node reads it for `h, t > 0`; the proof does not read
them (dropped on 2026-11-15, a strengthening). -/
theorem nine_point_family_levy_walk {h t : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℕ → Ω → Zd 2) (G : Ω → ℕ) (hXm : ∀ i, Measurable (X i)) (hGm : Measurable G)
    (hX : iIndepFun X P)
    (hXlaw : ∀ (i : ℕ) (n : Zd 2), (P {ω | X i ω = n}).toReal = ninePointStep n)
    (hG : IndepFun G (fun ω i => X i ω) P)
    (hGlaw : ∀ k : ℕ, (P {ω | G ω = k}).toReal = (1 - ninePointP h t) * ninePointP h t ^ k) :
    ∀ n : Zd 2,
      (P {ω | ∑ i ∈ Finset.range (G ω), X i ω = n}).toReal = ninePointHelmholtz h t n := by
  intro n
  have hFm : ∀ k : ℕ, Measurable fun x : ℕ → Zd 2 => ∑ i ∈ Finset.range k, x i :=
    fun k => Finset.measurable_sum _ fun i _ => measurable_pi_apply i
  have hSm : ∀ k : ℕ, Measurable fun ω => ∑ i ∈ Finset.range k, X i ω :=
    fun k => Finset.measurable_sum _ fun i _ => hXm i
  have hind : ∀ k : ℕ, IndepFun G (fun ω => ∑ i ∈ Finset.range k, X i ω) P :=
    fun k => hG.comp measurable_id (hFm k)
  have hset : {ω | ∑ i ∈ Finset.range (G ω), X i ω = n} =
      ⋃ k, {ω | G ω = k} ∩ {ω | ∑ i ∈ Finset.range k, X i ω = n} := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro hω
      exact ⟨G ω, rfl, hω⟩
    · rintro ⟨k, h1, h2⟩
      rwa [h1]
  rw [hset, measure_iUnion]
  · have hterm : ∀ k : ℕ, P ({ω | G ω = k} ∩ {ω | ∑ i ∈ Finset.range k, X i ω = n}) =
        P {ω | G ω = k} * P {ω | ∑ i ∈ Finset.range k, X i ω = n} := fun k =>
      (hind k).measure_inter_preimage_eq_mul _ _ (measurableSet_singleton k)
        (measurableSet_singleton n)
    simp only [hterm]
    rw [ENNReal.tsum_toReal_eq fun k => ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, hGlaw, prob_sum_range_eq_kpow hXm hX hXlaw]
    change _ = (1 - ninePointP h t) * ∑' k : ℕ, ninePointP h t ^ k * kpow ninePointStep k n
    rw [← tsum_mul_left]
    congr 1
    funext k
    ring
  · intro a b hab
    exact Disjoint.mono inter_subset_left inter_subset_left
      (disjoint_left.2 fun ω h1 h2 => hab ((h1 : G ω = a).symm.trans h2))
  · intro k
    exact (hGm (measurableSet_singleton k)).inter (hSm k (measurableSet_singleton n))

/-! ## `prop:nine-point-family-levy`, the Lévy measure -/


/-- **`prop:nine-point-family-levy`, the Lévy measure.** As a law on `hℤ²`, `κ^9_t` is infinitely
divisible: the compound Poisson law with Lévy measure `∑_{k ≥ 1} (p^k/k) σ_9^{*k}` restricted to
the nonzero points. -/
theorem nine_point_family_levy_compound {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    IsInfinitelyDivisible (zdLaw 2 h (ninePointHelmholtz h t)) ∧
      HasLevyMeasure (zdLaw 2 h (ninePointHelmholtz h t))
        (resolventLevy (ninePointP h t) (zdLaw 2 h ninePointStep)) ∧
      zdLaw 2 h (ninePointHelmholtz h t) =
        compoundPoissonLaw (resolventLevy (ninePointP h t) (zdLaw 2 h ninePointStep)) := by
  obtain ⟨⟨hprob, hs, -, -⟩, -, hp0, hp1, heq⟩ := resolvent_masks_exact_4_nine hh ht
  have hP : 10 * t ^ 2 / (3 * h ^ 2 + 10 * t ^ 2) = ninePointP h t := by
    unfold ninePointP
    field_simp
  rw [hP] at hp0 hp1 heq
  haveI := hprob
  rw [heq]
  exact resolventMask_compoundPoisson hs hp0.le hp1

end Pyramids
