/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Price.ResolventInstances
import Pyramids.RecursionHelmholtz

/-!
# `lem:exact-ladder-powers` and `prop:frame-pyramid-index`: convolution powers of an exact ladder

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `lem:exact-ladder-powers` and
`prop:frame-pyramid-index`. Review round 1 of the computation paper, item R3 (2026-11-28).

## The route

* **The family.** If `(μ_{s,t})` carries the ladder of `(w, q)`, then `(μ_{s,t}^{*γ})` carries
  that of `(w^{*γ}, q)` (`carriesLatticeLadder_convPow`), straight from the definition: the
  transform of `μ^{*γ}` is `μ̂^γ`, so `(μ ∗ ν)^{*γ} = μ^{*γ} ∗ ν^{*γ}` (`convPow_conv_Rd`),
  `δ₀^{*γ} = δ₀` (`convPow_dirac_zero`), a dilation passes through the power
  (`convPow_map_smul`), and the transforms stay continuous in `(s, t)`. No cited fact is read.
* **The mask.** For `γ ≥ 1`, `w^{*γ}` is a probability law, symmetric (`convPow_map_neg`), carried
  by any measurable additively closed set containing `0` that carries `w` (`convPow_compl_null`),
  and not `δ₀` (`convPow_ne_dirac_of_symm`): `ŵ` is real, so `ŵ(τω)` is a continuous real
  function of `τ` with `|ŵ(τω)| = 1` if `w^{*γ} = δ₀`, and it is `1` at `τ = 0`; it cannot reach
  `-1` without passing `0`, so `ŵ = 1` and `w = δ₀`.
* **The frame pyramid of index `γ`** (`frame_pyramid_index`): `((λ^L_a)^{*γ})^{⊗d}` is
  `((λ^L_a)^{⊗d})^{*γ}` (`tensorPow_convPow`), whose ladder is exact by
  `prop:grid-pyramid-not-isotropic`(3) (`grid_pyramid_not_isotropic_3`) and the lemma. The
  corollary reads the cited facts that clause reads; the lemma reads none.
-/

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter
open ScaleSpace (convPow)
open scoped Topology ENNReal RealInnerProductSpace

variable {d : ℕ}

/-! ## Convolution powers of finite measures on `ℝ^d` -/

/-- `(μ ∗ ν)^{*n} = μ^{*n} ∗ ν^{*n}`: both have the transform `(μ̂ ν̂)^n`. -/
theorem convPow_conv_Rd (μ ν : Measure (Rd d)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (n : ℕ) :
    convPow (μ ∗ ν) n = convPow μ n ∗ convPow ν n := by
  haveI := ScaleSpace.isFiniteMeasure_convPow_Rd μ n
  haveI := ScaleSpace.isFiniteMeasure_convPow_Rd ν n
  haveI := ScaleSpace.isFiniteMeasure_convPow_Rd (μ ∗ ν) n
  refine Measure.ext_of_charFun (funext fun ω => ?_)
  rw [charFun_convPow, charFun_conv, charFun_conv, charFun_convPow, charFun_convPow, mul_pow]

/-- `δ₀^{*n} = δ₀`. -/
theorem convPow_dirac_zero (n : ℕ) :
    convPow (Measure.dirac (0 : Rd d)) n = Measure.dirac 0 := by
  haveI := ScaleSpace.isFiniteMeasure_convPow_Rd (Measure.dirac (0 : Rd d)) n
  refine Measure.ext_of_charFun (funext fun ω => ?_)
  rw [charFun_convPow, charFun_dirac]
  simp

/-- **A power of a symmetric law other than `δ₀` is not `δ₀`.** The transform `ŵ` is real; along
the ray through `ω` it is a continuous real function, `1` at the origin and of modulus `1`
everywhere when `ŵ^γ = 1`, so by the intermediate value theorem it is `1` at `ω`. -/
theorem convPow_ne_dirac_of_symm {w : Measure (Rd d)} [IsProbabilityMeasure w]
    (hs : w.map (fun x => -x) = w) (hne : w ≠ Measure.dirac 0) {γ : ℕ} (hγ : 1 ≤ γ) :
    convPow w γ ≠ Measure.dirac 0 := by
  intro h
  have hpow : ∀ ω, charFun w ω ^ γ = 1 := fun ω => by
    have := congrArg (fun m => charFun m ω) h
    rw [charFun_convPow, charFun_dirac] at this
    simpa using this
  apply hne
  refine eq_dirac_of_charFun_one fun ω => ?_
  set g : ℝ → ℝ := fun τ => (charFun w (τ • ω)).re with hg
  have hc : ∀ τ : ℝ, charFun w (τ • ω) = (g τ : ℂ) := fun τ =>
    Complex.ext (by simp [hg]) (by simp [hg, charFun_im_eq_zero_of_symm hs])
  have hg1 : ∀ τ, g τ ^ γ = 1 := fun τ => by
    have := hpow (τ • ω)
    rw [hc τ] at this
    exact_mod_cast this
  have hgabs : ∀ τ, |g τ| = 1 := fun τ => by
    have h1 : |g τ| ^ γ = 1 := by rw [pow_abs, hg1, abs_one]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by omega)).1 h1
  have hgc : Continuous g :=
    Complex.continuous_re.comp (continuous_charFun.comp (continuous_id.smul continuous_const))
  have hg0 : g 0 = 1 := by simp [hg, charFun_zero]
  have hgone : g 1 = 1 := by
    by_contra hne1
    have hneg : g 1 = -1 := ((abs_eq zero_le_one).1 (hgabs 1)).resolve_left hne1
    obtain ⟨c, -, hc0⟩ := intermediate_value_Icc' zero_le_one hgc.continuousOn
      (show (0 : ℝ) ∈ Icc (g 1) (g 0) from ⟨by linarith, by linarith⟩)
    have := hgabs c
    rw [hc0, abs_zero] at this
    exact zero_ne_one this
  have := hc 1
  rw [one_smul, hgone] at this
  simpa using this

/-! ## `lem:exact-ladder-powers` -/

/-- **`lem:exact-ladder-powers`(1)**: for `γ ≥ 1`, `w^{*γ}` is a mask on `S` when `w` is, for any
measurable set `S` that contains `0` and is closed under addition (`ℝ^d`, or a lattice `Γ`). -/
theorem isLatticeMask_convPow {S : Set (Rd d)} (hS : MeasurableSet S) (h0 : (0 : Rd d) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {w : Measure (Rd d)} (hw : IsLatticeMask S w)
    {γ : ℕ} (hγ : 1 ≤ γ) : IsLatticeMask S (convPow w γ) := by
  obtain ⟨hprob, hs, hne, hcarr⟩ := hw
  haveI := hprob
  exact ⟨inferInstance, convPow_map_neg w hs γ, convPow_ne_dirac_of_symm hs hne hγ,
    convPow_compl_null hS h0 hadd w hcarr γ⟩

/-- **`lem:exact-ladder-powers`(2)**: if `(μ_{s,t})` carries the ladder of `(w, q)`, then
`(μ_{s,t}^{*γ})` carries the ladder of `(w^{*γ}, q)`. -/
theorem carriesLatticeLadder_convPow {q : ℝ} {w : Measure (Rd d)} {μ : ℝ → ℝ → Measure (Rd d)}
    (h : CarriesLatticeLadder q w μ) (γ : ℕ) :
    CarriesLatticeLadder q (convPow w γ) (fun s t => convPow (μ s t) γ) := by
  obtain ⟨hq, hH, hC, hw⟩ := h
  refine ⟨hq, ⟨fun s t hs hst => ?_, fun t ht => ?_, fun r s t hr hrs hst => ?_, fun ω => ?_⟩,
    ⟨hC.1, fun s t hs hst => ?_⟩, ?_⟩
  · haveI := hH.isProbability s t hs hst
    infer_instance
  · show convPow (μ t t) γ = Measure.dirac 0
    rw [hH.diag t ht, convPow_dirac_zero]
  · haveI := hH.isProbability s t (hr.trans hrs) hst
    haveI := hH.isProbability r s hr hrs
    show convPow (μ r t) γ = convPow (μ s t) γ ∗ convPow (μ r s) γ
    rw [hH.cascade r s t hr hrs hst, convPow_conv_Rd]
  · refine ((hH.continuous ω).pow γ).congr fun p hp => ?_
    haveI := hH.isProbability p.1 p.2 hp.1 hp.2
    show charFun (convPow (μ p.1 p.2) γ) ω = charFun (μ p.1 p.2) ω ^ γ
    rw [charFun_convPow]
  · haveI := hH.isProbability s t hs hst
    show (convPow (μ s t) γ).map (fun x => q • x) = convPow (μ (q * s) (q * t)) γ
    rw [← convPow_map_smul, hC.2 s t hs hst]
  · show convPow (μ 1 q) γ = convPow w γ
    rw [hw]

/-- **`lem:exact-ladder-powers`, the last sentence**: the ladder of `(w^{*γ}, q)` is exact when
that of `(w, q)` is. -/
theorem exact_ladder_convPow {q : ℝ} {w : Measure (Rd d)} (h : IsExactLatticePyramid q w)
    (γ : ℕ) : IsExactLatticePyramid q (convPow w γ) := by
  obtain ⟨μ, hμ⟩ := h
  exact ⟨_, carriesLatticeLadder_convPow hμ γ⟩

/-- **`lem:exact-ladder-powers`**, its clauses together: for `q > 1`, a mask `w` on `S` (`S` as in
`isLatticeMask_convPow`) and `γ ≥ 1`, `w^{*γ}` is a mask on `S`; every family carrying the ladder
of `(w, q)` gives, by its `γ`-th powers, one carrying the ladder of `(w^{*γ}, q)`; and so the ladder
of `(w^{*γ}, q)` is exact when that of `(w, q)` is. -/
theorem exact_ladder_powers {S : Set (Rd d)} (hS : MeasurableSet S) (h0 : (0 : Rd d) ∈ S)
    (hadd : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {q : ℝ} {w : Measure (Rd d)} (hw : IsLatticeMask S w)
    {γ : ℕ} (hγ : 1 ≤ γ) :
    IsLatticeMask S (convPow w γ) ∧
      (∀ μ : ℝ → ℝ → Measure (Rd d), CarriesLatticeLadder q w μ →
        CarriesLatticeLadder q (convPow w γ) (fun s t => convPow (μ s t) γ)) ∧
      (IsExactLatticePyramid q w → IsExactLatticePyramid q (convPow w γ)) :=
  ⟨isLatticeMask_convPow hS h0 hadd hw hγ, fun _ hμ => carriesLatticeLadder_convPow hμ γ,
    fun h => exact_ladder_convPow h γ⟩

/-! ## `prop:frame-pyramid-index` -/

/-- `(m^{*γ})^{⊗d} = (m^{⊗d})^{*γ}`: both have the transform `∏ᵢ m̂(ωᵢ)^γ`. -/
theorem tensorPow_convPow (m : Measure ℝ) [IsProbabilityMeasure m] (γ : ℕ) :
    tensorPow d (convPow m γ) = convPow (tensorPow d m) γ := by
  haveI := ScaleSpace.isProbabilityMeasure_convPow_real m γ
  obtain ⟨hp1, hc1⟩ := tensorPow_charFun (d := d) (m := convPow m γ)
  obtain ⟨hp2, hc2⟩ := tensorPow_charFun (d := d) (m := m)
  haveI := hp1
  haveI := hp2
  haveI := ScaleSpace.isFiniteMeasure_convPow_Rd (tensorPow d m) γ
  refine Measure.ext_of_charFun (funext fun ω => ?_)
  rw [hc1, charFun_convPow, hc2, ← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => charFun_convPow_real m γ (ω i)

/-- `hℤ^d` contains `0` and is closed under addition. -/
theorem zero_mem_gridSet (h : ℝ) : (0 : Rd d) ∈ gridSet d h :=
  ⟨0, by ext i; simp [latticePt]⟩

theorem add_mem_gridSet {h : ℝ} {x y : Rd d} (hx : x ∈ gridSet d h) (hy : y ∈ gridSet d h) :
    x + y ∈ gridSet d h := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨n, rfl⟩ := hy
  refine ⟨m + n, ?_⟩
  ext i
  simp [latticePt, mul_add]

/-- **`prop:frame-pyramid-index`**: for `d ≥ 1`, `h > 0`, `0 < a < 1`, `q > 1` and an integer
`γ ≥ 1`, the frame mask of index `γ`, `((λ^L_a)^{*γ})^{⊗d}`, equals `((λ^L_a)^{⊗d})^{*γ}`, is a
mask on `hℤ^d`, and its grid pyramid is exact. -/
theorem frame_pyramid_index (hd : 1 ≤ d) {h a : ℝ} (hh : 0 < h) (ha0 : 0 < a) (ha1 : a < 1)
    {q : ℝ} (hq : 1 < q) {γ : ℕ} (hγ : 1 ≤ γ) :
    tensorPow d (convPow (gridLaw h (geomKernel a)) γ) =
        convPow (tensorPow d (gridLaw h (geomKernel a))) γ ∧
      IsLatticeMask (gridSet d h) (tensorPow d (convPow (gridLaw h (geomKernel a)) γ)) ∧
      IsExactLatticePyramid q (tensorPow d (convPow (gridLaw h (geomKernel a)) γ)) := by
  haveI := isProbabilityMeasure_geomMask ha0 ha1 h
  have heq := tensorPow_convPow (d := d) (gridLaw h (geomKernel a)) γ
  obtain ⟨hmask, hex, -⟩ := grid_pyramid_not_isotropic_3 (d := d) hd hh ha0 ha1 hq
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact isLatticeMask_convPow (countable_gridSet h).measurableSet (zero_mem_gridSet h)
      (fun x hx y hy => add_mem_gridSet hx hy) hmask hγ
  · rw [heq]
    exact exact_ladder_convPow hex γ

end Pyramids
