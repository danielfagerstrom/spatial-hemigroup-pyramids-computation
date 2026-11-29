/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.DiscreteHelmholtz
import Pyramids.Helmholtz.NinePointFamily
import Pyramids.Defs.Computation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# `lem:subsampling-alias`: the alias formula and the renormalized subsamples

Blueprint: `blueprint/src/parts/07-computation.tex`, `lem:subsampling-alias`. Phase 5, wave 1b
(`subsampling_alias`) and wave 1f (`subsampling_alias_renorm`).

The sum `∑_{r ∈ {0,…,q-1}²} e^{2πi⟨n,r⟩/q}` is the product of two geometric sums of `q`-th roots
of unity, `q²` when `q ∣ n` and `0` otherwise (`sum_Ico_exp_root`). Exchanging this finite sum with
the absolutely convergent Fourier series of `K` leaves the terms on `qℤ²`, which are the
subsample's (`Function.Injective.tsum_eq`). The mass is the transfer at `Θ = 0`.

The renormalized forms: for a summable kernel with real transfer `f`, the renormalized subsample
has transfer `(f(θ_0) + ∑_{r ≠ 0} f(θ_r))/(f(0) + ∑_{r ≠ 0} f(2πr/q))`
(`gridFourier_renormSubsample`). The stencil's kernel has transfer `m` (`gridFourier_stencilKernel`,
from `prop:discrete-helmholtz` and `prop:nine-point-family`(1)), its powers `m^γ`, and `m(0) = 1`.
Periodicity and evenness: `D̃` is a polynomial in `cos θ₁, cos θ₂`, so it is even and
`2π`-periodic; the map `r ↦ cr + v`, `c = ±1`, read modulo `q`, permutes `{0, …, q-1}²`
(`sum_aliasReps_affine`), and the full sum over the classes is unchanged by it.
-/

namespace Pyramids

open Complex

/-- `{0, …, q-1}` in `ℤ` is the image of `range q`. -/
theorem Ico_zero_eq_map_range (q : ℕ) :
    Finset.Ico (0 : ℤ) q = (Finset.range q).map ⟨(Nat.cast : ℕ → ℤ), Nat.cast_injective⟩ := by
  ext r
  simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨r.toNat, by omega, by omega⟩
  · rintro ⟨a, ha, rfl⟩
    omega

/-- **The sum of the `q`-th roots of unity `e^{2πinr/q}`** over `r ∈ {0, …, q-1}` is `q` when
`q ∣ n` and `0` otherwise. -/
theorem sum_Ico_exp_root (q : ℕ) (hq : q ≠ 0) (n : ℤ) :
    ∑ r ∈ Finset.Ico (0 : ℤ) q, cexp (((n * r : ℤ) : ℂ) * (2 * Real.pi * I / q)) =
      if (q : ℤ) ∣ n then (q : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp q hq
  set ζ := cexp (2 * Real.pi * I / q) with hζdef
  have e : ∀ r : ℤ, cexp (((n * r : ℤ) : ℂ) * (2 * Real.pi * I / q)) = (ζ ^ n) ^ r := by
    intro r
    rw [Complex.exp_int_mul, ← zpow_mul]
  simp_rw [e]
  rw [Ico_zero_eq_map_range, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, zpow_natCast]
  split_ifs with hd
  · have : ζ ^ n = 1 := (hζ.zpow_eq_one_iff_dvd n).2 hd
    simp [this]
  · have hne : ζ ^ n ≠ 1 := fun h => hd ((hζ.zpow_eq_one_iff_dvd n).1 h)
    rw [geom_sum_eq hne]
    have : (ζ ^ n) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    rw [this, sub_self, zero_div]

/-- The phase `⟨n, (Θ + 2πr)/q⟩` splits. -/
theorem phase_aliasPt (q : ℕ) (hq : q ≠ 0) (Θ : Fin 2 → ℝ) (r n : Zd 2) :
    cexp (((∑ i, (n i : ℝ) * aliasPt q Θ r i : ℝ) : ℂ) * I) =
      cexp ((((∑ i, (n i : ℝ) * Θ i) / q : ℝ) : ℂ) * I) *
        ∏ i, cexp (((n i * r i : ℤ) : ℂ) * (2 * Real.pi * I / q)) := by
  rw [← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq
  simp only [aliasPt, Fin.sum_univ_two]
  push_cast
  field_simp
  ring

/-- **`lem:subsampling-alias`, the general formula.** For `q ≥ 2` and a summable kernel `K` on
`ℤ²`, the subsample `k ↦ K(qk)` is summable, its transfer is
`q⁻² ∑_{r ∈ (ℤ/q)²} K̂((Θ + 2πr)/q)` at every `Θ ∈ ℝ²`, and its mass is
`q⁻² ∑_r K̂(2πr/q)`. -/
theorem subsampling_alias {q : ℕ} (hq : 2 ≤ q) {K : Zd 2 → ℝ} (hK : Summable K) :
    Summable (subsample q K) ∧
      (∀ Θ : Fin 2 → ℝ, gridFourier (subsample q K) Θ =
        ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ r ∈ aliasReps q, gridFourier K (aliasPt q Θ r)) ∧
      ((∑' k, subsample q K k : ℝ) : ℂ) =
        ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ r ∈ aliasReps q, gridFourier K (aliasPt q 0 r) := by
  have hq0 : q ≠ 0 := by omega
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq0
  have hinj : Function.Injective fun k : Zd 2 => (q : ℤ) • k := smul_right_injective _ hqZ
  have hsum : Summable (subsample q K) := hK.comp_injective hinj
  -- the transfer
  have htr : ∀ Θ : Fin 2 → ℝ, gridFourier (subsample q K) Θ =
      ((((q : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ r ∈ aliasReps q, gridFourier K (aliasPt q Θ r) := by
    intro Θ
    set E : Zd 2 → ℂ := fun n => (K n : ℂ) * cexp ((((∑ i, (n i : ℝ) * Θ i) / q : ℝ) : ℂ) * I)
      with hE
    have hEs : Summable E := by
      refine Summable.of_norm (hK.norm.congr fun n => ?_)
      simp only [hE, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    -- the indicator of `qℤ²`
    have hind : ∀ n : Zd 2, ∑ r ∈ aliasReps q, ∏ i, cexp (((n i * r i : ℤ) : ℂ) *
        (2 * Real.pi * I / q)) = if (∀ i, (q : ℤ) ∣ n i) then ((q : ℂ) ^ 2) else 0 := by
      intro n
      rw [aliasReps, ← Finset.prod_univ_sum (t := fun _ => Finset.Ico (0 : ℤ) q)
        (f := fun i r => cexp (((n i * r : ℤ) : ℂ) * (2 * Real.pi * I / q)))]
      simp_rw [sum_Ico_exp_root q hq0]
      rw [Fin.prod_univ_two]
      have hiff : (∀ i : Fin 2, (q : ℤ) ∣ n i) ↔ ((q : ℤ) ∣ n 0 ∧ (q : ℤ) ∣ n 1) :=
        ⟨fun h => ⟨h 0, h 1⟩, fun h i => by fin_cases i; exacts [h.1, h.2]⟩
      simp only [hiff]
      split_ifs <;> simp_all; ring
    have hrhs : ∑ r ∈ aliasReps q, gridFourier K (aliasPt q Θ r) =
        ∑' n, E n * (if (∀ i, (q : ℤ) ∣ n i) then ((q : ℂ) ^ 2) else 0) := by
      simp only [gridFourier]
      rw [← Summable.tsum_finsetSum]
      · congr 1
        funext n
        simp_rw [phase_aliasPt q hq0 Θ _ n]
        rw [← hind n, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [hE]
        ring
      · intro r _
        refine Summable.of_norm (hK.norm.congr fun n => ?_)
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
    rw [hrhs]
    -- reindex the sum over `qℤ²`
    have hsupp : Function.support (fun n : Zd 2 => E n * (if (∀ i, (q : ℤ) ∣ n i) then
        ((q : ℂ) ^ 2) else 0)) ⊆ Set.range fun k : Zd 2 => (q : ℤ) • k := by
      intro n hn
      by_contra hr
      apply hn
      have : ¬ ∀ i, (q : ℤ) ∣ n i := by
        intro hall
        apply hr
        choose k hk using hall
        exact ⟨k, funext fun i => by simp [hk i]⟩
      simp [this]
    rw [← hinj.tsum_eq hsupp, gridFourier, ← tsum_mul_left]
    congr 1
    funext k
    have hdv : ∀ i, (q : ℤ) ∣ ((q : ℤ) • k) i := fun i => ⟨k i, by simp⟩
    rw [if_pos hdv]
    simp only [hE, subsample]
    have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq0
    have : ((∑ i, ((((q : ℤ) • k) i : ℤ) : ℝ) * Θ i) / q : ℝ) = ∑ i, (k i : ℝ) * Θ i := by
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      rw [div_eq_iff hqR, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this]
    have hqC : ((q : ℂ) ^ 2) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hq0
    have hqC1 : (q : ℂ) ≠ 0 := by exact_mod_cast hq0
    push_cast
    field_simp
  refine ⟨hsum, htr, ?_⟩
  rw [← htr 0, gridFourier, Complex.ofReal_tsum]
  congr 1
  funext k
  simp

/-! ## The stencil's symbol in the phase variable -/

/-- `D̃_5(θ) = h²D_h(θ)`, the five-point symbol of `prop:discrete-helmholtz` at the phase `θ`. -/
theorem subsTildeD_five_gridSymbol {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD .five h θ = h ^ 2 * gridSymbol h θ := by
  simp only [subsTildeD, stencilSymbol, fivePointSymbol, smul_inv_smul₀ hh]

/-- `D̃_5(θ) = g(θ₁) + g(θ₂)`. -/
theorem subsTildeD_five {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD .five h θ = gcos (θ 0) + gcos (θ 1) := by
  rw [subsTildeD_five_gridSymbol hh, gridSymbol, Fin.sum_univ_two, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero 2 hh), one_mul]
  rfl

/-- `D̃_9(θ) = 10/3 - 4/3(cos θ₁ + cos θ₂) - 2/3 cos θ₁ cos θ₂`. -/
theorem subsTildeD_nine {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD .nine h θ = 10 / 3 - 4 / 3 * (Real.cos (θ 0) + Real.cos (θ 1)) -
      2 / 3 * (Real.cos (θ 0) * Real.cos (θ 1)) := by
  simp only [subsTildeD, stencilSymbol, ninePointSymbol, Pi.smul_apply, smul_eq_mul,
    mul_inv_cancel_left₀ hh]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hh), one_mul]

/-- `D̃` is `2π`-periodic in each coordinate. -/
theorem subsTildeD_periodic (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ)
    (k : Zd 2) :
    subsTildeD s h (fun j => θ j + 2 * Real.pi * k j) = subsTildeD s h θ := by
  have hc : ∀ j, Real.cos (θ j + 2 * Real.pi * k j) = Real.cos (θ j) := fun j => by
    rw [show θ j + 2 * Real.pi * k j = θ j + (k j : ℝ) * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  cases s
  · simp only [subsTildeD_five hh, gcos, hc]
  · simp only [subsTildeD_nine hh, hc]

/-- `D̃` is even. -/
theorem subsTildeD_neg (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (θ : Fin 2 → ℝ) :
    subsTildeD s h (-θ) = subsTildeD s h θ := by
  cases s
  · simp only [subsTildeD_five hh, gcos, Pi.neg_apply, Real.cos_neg]
  · simp only [subsTildeD_nine hh, Pi.neg_apply, Real.cos_neg]

theorem subsTildeD_zero (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) : subsTildeD s h 0 = 0 := by
  cases s
  · simp [subsTildeD_five hh, gcos]
  · simp only [subsTildeD_nine hh, Pi.zero_apply, Real.cos_zero]; norm_num

theorem subsTransfer_periodic (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (t : ℝ)
    (θ : Fin 2 → ℝ) (k : Zd 2) :
    subsTransfer s h t (fun j => θ j + 2 * Real.pi * k j) = subsTransfer s h t θ := by
  simp only [subsTransfer, subsTildeD_periodic s hh]

theorem subsTransfer_neg (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (t : ℝ) (θ : Fin 2 → ℝ) :
    subsTransfer s h t (-θ) = subsTransfer s h t θ := by
  simp only [subsTransfer, subsTildeD_neg s hh]

/-- `m(0) = 1`. -/
theorem subsTransfer_zero (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    subsTransfer s h t 0 = 1 := by
  rw [subsTransfer, subsTildeD_zero s hh.ne', add_zero, div_self (by positivity)]

/-- **The transfer of the stencil's kernel is `m`** (`prop:discrete-helmholtz` at `d = 2`, and
`prop:nine-point-family`(1)). -/
theorem gridFourier_stencilKernel (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (θ : Fin 2 → ℝ) :
    gridFourier (stencilKernel s h t) θ = (subsTransfer s h t θ : ℂ) := by
  have key : ∀ G : ℝ, (1 + t ^ 2 * G)⁻¹ = (h / t) ^ 2 / ((h / t) ^ 2 + h ^ 2 * G) := by
    intro G
    rw [show (h / t) ^ 2 + h ^ 2 * G = (h / t) ^ 2 * (1 + t ^ 2 * G) by
      field_simp, div_mul_cancel_left₀ (by positivity)]
  cases s
  · rw [stencilKernel, gridFourier_discreteHelmholtz (by norm_num) hh ht, subsTransfer,
      subsTildeD_five_gridSymbol hh.ne', key]
  · have e := gridFourier_ninePointHelmholtz hh ht (h⁻¹ • θ)
    rw [smul_inv_smul₀ hh.ne'] at e
    rw [stencilKernel, e, subsTransfer, key]
    rfl

theorem summable_stencilKernel (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    Summable (stencilKernel s h t) := by
  cases s
  · exact (isProbKernel_discreteHelmholtz (d := 2) (by norm_num) hh ht).2.1
  · exact (isProbKernel_ninePointHelmholtz hh ht).2.1

/-! ## Sums over the classes of `(ℤ/q)²` -/

theorem mem_aliasReps {q : ℕ} {r : Zd 2} : r ∈ aliasReps q ↔ ∀ j, 0 ≤ r j ∧ r j < q := by
  simp only [aliasReps, Fintype.mem_piFinset, Finset.mem_Ico]

theorem zero_mem_aliasReps {q : ℕ} (hq : 0 < q) : (0 : Zd 2) ∈ aliasReps q :=
  mem_aliasReps.2 fun _ => ⟨le_rfl, by simpa using hq⟩

/-- **A sum over `{0, …, q-1}²` of a `q`-periodic function is unchanged by `r ↦ cr + v`**,
`c = ±1`: the map permutes the classes of `(ℤ/q)²`. -/
theorem sum_aliasReps_affine {q : ℕ} (hq : 0 < q) (F : Zd 2 → ℝ)
    (hF : ∀ r k : Zd 2, F (r + (q : ℤ) • k) = F r) {c : ℤ} (hc : c * c = 1) (v : Zd 2) :
    ∑ r ∈ aliasReps q, F (c • r + v) = ∑ r ∈ aliasReps q, F r := by
  have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
  have hmod : ∀ x : ℤ, 0 ≤ x % (q : ℤ) ∧ x % (q : ℤ) < q := fun x =>
    ⟨Int.emod_nonneg x hqZ.ne', Int.emod_lt_of_pos x hqZ⟩
  refine Finset.sum_nbij' (fun r j => (c * r j + v j) % (q : ℤ))
    (fun r j => (c * (r j - v j)) % (q : ℤ)) (fun r _ => mem_aliasReps.2 fun j => hmod _)
    (fun r _ => mem_aliasReps.2 fun j => hmod _) ?_ ?_ ?_
  · intro r hr
    funext j
    obtain ⟨h0, h1⟩ := mem_aliasReps.1 hr j
    have e : (c * ((c * r j + v j) % (q : ℤ) - v j)) % (q : ℤ) = (c * ((c * r j + v j) - v j))
        % (q : ℤ) := ((Int.mod_modEq _ _).sub_right _).mul_left _
    simp only
    rw [e, show c * (c * r j + v j - v j) = (c * c) * r j by ring, hc, one_mul,
      Int.emod_eq_of_lt h0 h1]
  · intro r hr
    funext j
    obtain ⟨h0, h1⟩ := mem_aliasReps.1 hr j
    have e : (c * ((c * (r j - v j)) % (q : ℤ)) + v j) % (q : ℤ) =
        (c * (c * (r j - v j)) + v j) % (q : ℤ) :=
      (((Int.mod_modEq _ _).mul_left _).add_right _)
    simp only
    rw [e, show c * (c * (r j - v j)) + v j = (c * c) * (r j - v j) + v j by ring, hc, one_mul,
      sub_add_cancel, Int.emod_eq_of_lt h0 h1]
  · intro r _
    have e : c • r + v = (fun j => (c * r j + v j) % (q : ℤ)) +
        (q : ℤ) • fun j => (c * r j + v j) / (q : ℤ) := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact (Int.emod_add_mul_ediv _ _).symm
    rw [e, hF]

/-- `θ_0 = Θ/q`. -/
theorem aliasPt_zero_right (q : ℕ) (Θ : Fin 2 → ℝ) : aliasPt q Θ 0 = (q : ℝ)⁻¹ • Θ := by
  funext j
  simp only [aliasPt, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero, Pi.smul_apply,
    smul_eq_mul]
  ring

/-- `θ_{r + qk} = θ_r + 2πk`. -/
theorem aliasPt_add_smul {q : ℕ} (hq : q ≠ 0) (Θ : Fin 2 → ℝ) (r k : Zd 2) :
    aliasPt q Θ (r + (q : ℤ) • k) = fun j => aliasPt q Θ r j + 2 * Real.pi * k j := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  funext j
  simp only [aliasPt, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast]
  field_simp
  ring

/-- The full sum `m(Θ/q)^γ + a_γ(Θ)` is the sum over all classes. -/
theorem fullAliasSum_eq (s : PlaneStencil) (h t : ℝ) {q : ℕ} (hq : 0 < q) (γ : ℕ)
    (Θ : Fin 2 → ℝ) :
    subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ + aliasSum s h t q γ Θ =
      ∑ r ∈ aliasReps q, subsTransfer s h t (aliasPt q Θ r) ^ γ := by
  rw [aliasSum, ← aliasPt_zero_right]
  exact Finset.add_sum_erase _ (fun r => subsTransfer s h t (aliasPt q Θ r) ^ γ)
    (zero_mem_aliasReps hq)

/-- The full sum over the classes is `q`-periodic in `r`. -/
theorem aliasTerm_periodic (s : PlaneStencil) {h : ℝ} (hh : h ≠ 0) (t : ℝ) {q : ℕ} (hq : q ≠ 0)
    (γ : ℕ) (Θ : Fin 2 → ℝ) (r k : Zd 2) :
    subsTransfer s h t (aliasPt q Θ (r + (q : ℤ) • k)) ^ γ =
      subsTransfer s h t (aliasPt q Θ r) ^ γ := by
  rw [aliasPt_add_smul hq, subsTransfer_periodic s hh]

/-! ## The renormalized subsample of a summable kernel -/

/-- **The renormalized alias formula.** If `K` is summable with real transfer `f`, the transfer of
its renormalized subsample is `(f(θ_0) + ∑_{r ≠ 0} f(θ_r)) / (f(0) + ∑_{r ≠ 0} f(2πr/q))`. -/
theorem gridFourier_renormSubsample {q : ℕ} (hq : 2 ≤ q) {K : Zd 2 → ℝ} (hK : Summable K)
    {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ θ, gridFourier K θ = (f θ : ℂ)) (Θ : Fin 2 → ℝ) :
    gridFourier (renormSubsample q K) Θ =
      (((f (aliasPt q Θ 0) + ∑ r ∈ (aliasReps q).erase 0, f (aliasPt q Θ r)) /
        (f (aliasPt q 0 0) + ∑ r ∈ (aliasReps q).erase 0, f (aliasPt q 0 r)) : ℝ) : ℂ) := by
  obtain ⟨-, htr, hmass⟩ := subsampling_alias hq hK
  have hmem := zero_mem_aliasReps (show 0 < q by omega)
  have hsum : ∀ Θ : Fin 2 → ℝ, ∑ r ∈ aliasReps q, gridFourier K (aliasPt q Θ r) =
      ((f (aliasPt q Θ 0) + ∑ r ∈ (aliasReps q).erase 0, f (aliasPt q Θ r) : ℝ) : ℂ) := by
    intro Θ
    simp_rw [hf]
    rw [← Finset.add_sum_erase _ _ hmem]
    push_cast
    rfl
  have hR : gridFourier (renormSubsample q K) Θ =
      (((∑' j, K ((q : ℤ) • j))⁻¹ : ℝ) : ℂ) * gridFourier (subsample q K) Θ := by
    simp only [gridFourier, renormSubsample, subsample]
    rw [← tsum_mul_left]
    congr 1
    funext n
    push_cast
    ring
  set A := f (aliasPt q Θ 0) + ∑ r ∈ (aliasReps q).erase 0, f (aliasPt q Θ r)
  set B := f (aliasPt q 0 0) + ∑ r ∈ (aliasReps q).erase 0, f (aliasPt q 0 r)
  have hm : ∑' j, K ((q : ℤ) • j) = ((q : ℝ) ^ 2)⁻¹ * B := by
    rw [hsum 0] at hmass
    exact_mod_cast hmass
  have hq2 : ((q : ℝ) ^ 2) ≠ 0 := by positivity
  have key : (∑' j, K ((q : ℤ) • j))⁻¹ * (((q : ℝ) ^ 2)⁻¹ * A) = A / B := by
    rw [hm, mul_inv, inv_inv, div_eq_mul_inv,
      show (q : ℝ) ^ 2 * B⁻¹ * (((q : ℝ) ^ 2)⁻¹ * A) = ((q : ℝ) ^ 2 * ((q : ℝ) ^ 2)⁻¹) * (A * B⁻¹)
        by ring, mul_inv_cancel₀ hq2, one_mul]
  rw [hR, htr, hsum, ← Complex.ofReal_mul, ← Complex.ofReal_mul, key]

/-- **`lem:subsampling-alias`, the renormalized subsamples.** In the setting
(`h, t > 0`, `q ≥ 2`, either stencil): `Ŝ(Θ) = (m(Θ/q) + a(Θ))/(1 + a(0))`;
`Ŝ_γ(Θ) = (m(Θ/q)^γ + a_γ(Θ))/(1 + a_γ(0))` for `γ ≥ 1`; the full sums
`m(Θ/q)^γ + a_γ(Θ)` are `2π`-periodic in each coordinate; and `a_γ` is even. -/
theorem subsampling_alias_renorm (s : PlaneStencil) {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    {q : ℕ} (hq : 2 ≤ q) :
    (∀ Θ : Fin 2 → ℝ, gridFourier (subsS s h t q) Θ =
      (((subsTransfer s h t ((q : ℝ)⁻¹ • Θ) + aliasSum s h t q 1 Θ) /
        (1 + aliasSum s h t q 1 0) : ℝ) : ℂ)) ∧
      (∀ γ : ℕ, 1 ≤ γ → ∀ Θ : Fin 2 → ℝ, gridFourier (subsSPow s h t q γ) Θ =
        (((subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ + aliasSum s h t q γ Θ) /
          (1 + aliasSum s h t q γ 0) : ℝ) : ℂ)) ∧
      (∀ γ : ℕ, 1 ≤ γ → ∀ (Θ : Fin 2 → ℝ) (i : Fin 2),
        subsTransfer s h t ((q : ℝ)⁻¹ • (Θ + Pi.single i (2 * Real.pi))) ^ γ +
            aliasSum s h t q γ (Θ + Pi.single i (2 * Real.pi)) =
          subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ + aliasSum s h t q γ Θ) ∧
      ∀ γ : ℕ, 1 ≤ γ → ∀ Θ : Fin 2 → ℝ, aliasSum s h t q γ (-Θ) = aliasSum s h t q γ Θ := by
  have hq0 : 0 < q := by omega
  have hqne : q ≠ 0 := by omega
  -- the transfer of `S_γ`, for every `γ`
  have hpow : ∀ γ : ℕ, ∀ Θ : Fin 2 → ℝ, gridFourier (subsSPow s h t q γ) Θ =
      (((subsTransfer s h t ((q : ℝ)⁻¹ • Θ) ^ γ + aliasSum s h t q γ Θ) /
        (1 + aliasSum s h t q γ 0) : ℝ) : ℂ) := by
    intro γ Θ
    have hK := summable_stencilKernel s hh ht
    rw [subsSPow, gridFourier_renormSubsample hq (summable_kpow hK γ)
      (f := fun θ => subsTransfer s h t θ ^ γ) (fun θ => by
        rw [gridFourier_kpow hK, gridFourier_stencilKernel s hh ht]; push_cast; rfl)]
    simp only [aliasPt_zero_right, smul_zero, subsTransfer_zero s hh ht, one_pow]
    rfl
  -- the full sum is unchanged by `r ↦ cr + v`
  have hfull : ∀ γ : ℕ, ∀ Θ : Fin 2 → ℝ, ∀ {c : ℤ}, c * c = 1 → ∀ v : Zd 2,
      ∑ r ∈ aliasReps q, subsTransfer s h t (aliasPt q Θ (c • r + v)) ^ γ =
        ∑ r ∈ aliasReps q, subsTransfer s h t (aliasPt q Θ r) ^ γ := fun γ Θ c hc v =>
    sum_aliasReps_affine hq0 (fun r => subsTransfer s h t (aliasPt q Θ r) ^ γ)
      (aliasTerm_periodic s hh.ne' t hqne γ Θ) hc v
  refine ⟨fun Θ => ?_, fun γ _ => hpow γ, fun γ _ Θ i => ?_, fun γ _ Θ => ?_⟩
  · have e : subsS s h t q = subsSPow s h t q 1 := by
      rw [subsS, subsSPow, kpow, kpow, kconv_deltaZ_left]
    rw [e, hpow 1 Θ, pow_one]
  · rw [fullAliasSum_eq s h t hq0, fullAliasSum_eq s h t hq0, ← hfull γ Θ (c := 1) (by norm_num)
      (Pi.single i 1)]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 2
    funext j
    simp only [aliasPt, one_smul, Pi.add_apply, Pi.single_apply]
    split_ifs <;> push_cast <;> ring
  · have e1 := fullAliasSum_eq s h t hq0 γ (-Θ)
    have e2 := fullAliasSum_eq s h t hq0 γ Θ
    have e3 := hfull γ Θ (c := -1) (by norm_num) 0
    have e4 : ∑ r ∈ aliasReps q, subsTransfer s h t (aliasPt q (-Θ) r) ^ γ =
        ∑ r ∈ aliasReps q, subsTransfer s h t (aliasPt q Θ ((-1 : ℤ) • r + 0)) ^ γ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← subsTransfer_neg s hh.ne' t]
      congr 2
      funext j
      simp only [aliasPt, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        add_zero]
      push_cast
      ring
    have e5 : subsTransfer s h t ((q : ℝ)⁻¹ • -Θ) = subsTransfer s h t ((q : ℝ)⁻¹ • Θ) := by
      rw [smul_neg, subsTransfer_neg s hh.ne']
    rw [e5] at e1
    linarith

/-- **`def:subsampling-setting`(3), the transfers are within twice the total variation**
(fidelity review, R17): for summable kernels `K`, `K'` on `ℤ²`,
`sup_Θ |K̂(Θ) - K̂'(Θ)| ≤ 2 TV(K, K')`, each `|e^{i⟨n,Θ⟩}|` being `1`. -/
theorem norm_gridFourier_sub_le_kernelTV {K K' : Zd 2 → ℝ} (hK : Summable K)
    (hK' : Summable K') (θ : Fin 2 → ℝ) :
    ‖gridFourier K θ - gridFourier K' θ‖ ≤ 2 * kernelTV K K' := by
  set e : Zd 2 → ℂ := fun n => cexp (((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I) with he
  have hn : ∀ (L : Zd 2 → ℝ) (n : Zd 2), ‖(L n : ℂ) * e n‖ = |L n| := by
    intro L n
    rw [norm_mul, he, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hs : ∀ L : Zd 2 → ℝ, Summable L → Summable fun n => (L n : ℂ) * e n := fun L hL =>
    Summable.of_norm (by simp_rw [hn]; exact hL.abs)
  have hsub : gridFourier K θ - gridFourier K' θ = ∑' n, ((K n - K' n : ℝ) : ℂ) * e n := by
    rw [gridFourier, gridFourier, ← (hs K hK).tsum_sub (hs K' hK')]
    refine tsum_congr fun n => ?_
    push_cast
    ring
  rw [hsub, kernelTV, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  have hd : Summable fun n => |K n - K' n| := (hK.sub hK').abs
  refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq ?_)
  · simp_rw [hn (fun n => K n - K' n)]
    exact hd
  · exact tsum_congr fun n => hn (fun n => K n - K' n) n

end Pyramids
