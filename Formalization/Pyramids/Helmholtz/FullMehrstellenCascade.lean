/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.FullMehrstellen
import Pyramids.Helmholtz.PositivityThreshold

/-!
# `prop:full-mehrstellen-cascade`: the Mehrstellen cascade above the threshold

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:full-mehrstellen-cascade`. Wave 2d: the
three declarations moved here from `PyramidsSkeleton.Ch05Helmholtz`, their statements unchanged.
Wave 2e (2026-11-14) dropped the unused hypotheses `1 ≤ γ` and, in the invariance, `0 < h`, a
strengthening.

## The route

The printed one.

* **A summable kernel on `ℤ²` is determined by its Fourier series** (`eq_of_gridFourier_eq`): its
  coefficients are `(4π²)⁻¹ ∫_{[-π,π]²} λ̂(θ) e^{-i⟨n,θ⟩} dθ` (`integral_gridFourier_mul_exp`),
  by integration term by term, as `mehrstellenCoeff_eq` computes them for one kernel.
* **The mixtures** `μ_{s,t} = (s²/t²)δ₀ + (1 - s²/t²)κ^M_t` have the transform
  `(1 + s²D^*)/(1 + t²D^*)` (`gridFourier_mehrMix`), and the product of the transforms of
  `μ_{s,t}` and `μ_{r,s}` is that of `μ_{r,t}`, so `μ_{s,t} * μ_{r,s} = μ_{r,t}`
  (`mehrMix_kconv`); the powers compose by `kpow_kconv`.
* **The signs** are `prop:positivity-threshold`; the invariance is that of `κ^M_t`
  (`prop:full-mehrstellen`(1)), through convolution powers.
-/

set_option linter.unusedSectionVars false

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter Complex
open scoped Topology ENNReal

/-! ## A summable kernel on `ℤ²` is determined by its Fourier series -/

/-- **The coefficient formula**: for a summable kernel `a` on `ℤ²`,
`∫_{[-π,π]²} â(θ) e^{-i⟨n,θ⟩} dθ = 4π² a(n)`. -/
theorem integral_gridFourier_mul_exp {a : Zd 2 → ℝ} (ha : Summable a) (n : Zd 2) :
    ∫ θ in Set.univ.pi (fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi),
        gridFourier a θ * Complex.exp (-(((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) =
      ((4 * Real.pi ^ 2 : ℝ) : ℂ) * (a n : ℂ) := by
  set S := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi) with hS
  set F : Zd 2 → (Fin 2 → ℝ) → ℂ := fun m θ =>
    (a m : ℂ) * Complex.exp (((∑ i, (((m - n) i : ℤ) : ℝ) * θ i : ℝ) : ℂ) * I) with hF
  have hint : ∀ θ : Fin 2 → ℝ, gridFourier a θ *
      Complex.exp (-(((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) = ∑' m, F m θ := by
    intro θ
    rw [gridFourier, ← tsum_mul_right]
    congr 1
    funext m
    simp only [hF]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    simp only [Fin.sum_univ_two, Pi.sub_apply]
    push_cast
    ring
  have hSc : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : ∀ m, Continuous (F m) := fun m => by
    simp only [hF]
    fun_prop
  have hFint : ∀ m, Integrable (F m) (volume.restrict S) := fun m =>
    (hcont m).continuousOn.integrableOn_compact hSc
  have hnorm : ∀ m θ, ‖F m θ‖ = ‖a m‖ := fun m θ => by
    simp only [hF]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  have hsum : Summable fun m => ∫ θ in S, ‖F m θ‖ := by
    simp_rw [hnorm, integral_const]
    exact ha.norm.const_smul _
  have hFm : ∀ m, ∫ θ in S, F m θ = (a m : ℂ) * (if m - n = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ)
      else 0) := by
    intro m
    simp only [hF]
    rw [integral_const_mul, integral_square_exp]
  simp_rw [hint]
  rw [← integral_tsum_of_summable_integral_norm hFint hsum]
  simp_rw [hFm]
  rw [tsum_eq_single n (fun m hm => by simp [sub_eq_zero, hm])]
  simp only [sub_self, ite_true]
  ring

/-- **A summable kernel on `ℤ²` is determined by its Fourier series.** -/
theorem eq_of_gridFourier_eq {a b : Zd 2 → ℝ} (ha : Summable a) (hb : Summable b)
    (h : ∀ θ, gridFourier a θ = gridFourier b θ) : a = b := by
  funext n
  have h1 := integral_gridFourier_mul_exp ha n
  have h2 := integral_gridFourier_mul_exp hb n
  simp_rw [h] at h1
  rw [h1] at h2
  have hpi : ((4 * Real.pi ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
    exact_mod_cast this.ne'
  exact_mod_cast (mul_left_cancel₀ hpi h2)

/-! ## The symbol `D^*` -/

/-- `1 - (h²/12)D_5(ω) = 2/3 + (cos hω₁ + cos hω₂)/6 ≥ 1/3`. -/
theorem one_sub_fivePoint {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    1 - h ^ 2 / 12 * fivePointSymbol h ω =
      2 / 3 + (Real.cos (h * ω 0) + Real.cos (h * ω 1)) / 6 := by
  have hθ : ∀ i, (h • ω) i = h * ω i := fun i => by simp
  have hh2 : h ^ 2 ≠ 0 := by positivity
  simp only [fivePointSymbol, gridSymbol, Fin.sum_univ_two, hθ]
  field_simp
  ring

/-- **`D^* ≥ 0`.** -/
theorem mehrstellenSymbol_nonneg {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    0 ≤ mehrstellenSymbol h ω := by
  rw [mehrstellenSymbol, one_sub_fivePoint hh]
  have := Real.neg_one_le_cos (h * ω 0)
  have := Real.neg_one_le_cos (h * ω 1)
  exact div_nonneg (ninePointSymbol_nonneg hh.ne' ω) (by linarith)

/-! ## The mixtures -/

section Mix

variable {h : ℝ} (hh : 0 < h)
include hh

/-- The one-step mixture `(s²/t²)δ₀ + (1 - s²/t²)κ^M_t`. -/
noncomputable def mehrMix (h s t : ℝ) (n : Zd 2) : ℝ :=
  s ^ 2 / t ^ 2 * deltaZ n + (1 - s ^ 2 / t ^ 2) * mehrstellenKernel h t n

omit hh in
theorem mehrstellenIncrement_eq (γ : ℕ) (s t : ℝ) :
    mehrstellenIncrement h γ s t = kpow (mehrMix h s t) γ := rfl

theorem summable_mehrstellenKernel {t : ℝ} (ht : 0 < t) : Summable (mehrstellenKernel h t) :=
  (full_mehrstellen_1 hh ht).2.2.2.2.2.2.1

theorem summable_mehrMix {s t : ℝ} (ht : 0 < t) : Summable (mehrMix h s t) :=
  (summable_deltaZ.mul_left _).add ((summable_mehrstellenKernel hh ht).mul_left _)

theorem gridFourier_mehrMix {s t : ℝ} (ht : 0 < t) (ω : Fin 2 → ℝ) :
    gridFourier (mehrMix h s t) (h • ω) =
      (((1 + s ^ 2 * mehrstellenSymbol h ω) / (1 + t ^ 2 * mehrstellenSymbol h ω) : ℝ) : ℂ) := by
  have hK := summable_mehrstellenKernel hh ht
  have hT := (full_mehrstellen_1 hh ht).2.2.2.2.2.2.2.2.2.2 ω
  unfold mehrMix
  rw [gridFourier_add_smul summable_deltaZ hK, gridFourier_deltaZ, hT]
  have hD := mehrstellenSymbol_nonneg hh ω
  have h1 : (1 : ℝ) + t ^ 2 * mehrstellenSymbol h ω ≠ 0 := by positivity
  have ht2 : t ^ 2 ≠ 0 := by positivity
  push_cast
  have h1' : (1 : ℂ) + (t : ℂ) ^ 2 * (mehrstellenSymbol h ω : ℂ) ≠ 0 := by exact_mod_cast h1
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring

/-- **The mixtures compose**: `μ_{s,t} * μ_{r,s} = μ_{r,t}` for `0 ≤ r < s < t`, the transforms
multiplying to the transform of `μ_{r,t}`. -/
theorem mehrMix_kconv {r s t : ℝ} (hr : 0 ≤ r) (hrs : r < s) (hst : s < t) :
    kconv (mehrMix h s t) (mehrMix h r s) = mehrMix h r t := by
  have hs : 0 < s := lt_of_le_of_lt hr hrs
  have ht : 0 < t := hs.trans hst
  refine eq_of_gridFourier_eq (summable_kconv (summable_mehrMix hh ht) (summable_mehrMix hh hs))
    (summable_mehrMix hh ht) fun θ => ?_
  have hθ : θ = h • (h⁻¹ • θ) := by rw [smul_smul, mul_inv_cancel₀ hh.ne', one_smul]
  rw [gridFourier_kconv (summable_mehrMix hh ht) (summable_mehrMix hh hs), hθ,
    gridFourier_mehrMix hh ht, gridFourier_mehrMix hh hs, gridFourier_mehrMix hh ht]
  set D := mehrstellenSymbol h (h⁻¹ • θ)
  have hD := mehrstellenSymbol_nonneg hh (h⁻¹ • θ)
  have h1 : (1 : ℝ) + s ^ 2 * D ≠ 0 := by positivity
  have h2 : (1 : ℝ) + t ^ 2 * D ≠ 0 := by positivity
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp

theorem isProbKernel_mehrMix {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hK : IsProbKernel (mehrstellenKernel h t)) : IsProbKernel (mehrMix h s t) := by
  have ht : 0 < t := lt_of_le_of_lt hs hst
  have hq0 : 0 ≤ s ^ 2 / t ^ 2 := by positivity
  have hq1 : s ^ 2 / t ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; exact pow_lt_pow_left₀ hst hs two_ne_zero
  refine ⟨fun n => ?_, (summable_deltaZ.mul_left _).add (hK.2.1.mul_left _), ?_⟩
  · unfold mehrMix
    exact add_nonneg (mul_nonneg hq0 (isProbKernel_deltaZ.1 n)) (mul_nonneg (by linarith) (hK.1 n))
  · unfold mehrMix
    rw [(summable_deltaZ.mul_left _).tsum_add (hK.2.1.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_deltaZ, hK.2.2]
    ring

end Mix

/-- `t ≥ h/√8` is `ν_h ≥ 1/8`. -/
theorem threshold_iff {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    h / Real.sqrt 8 ≤ t ↔ 1 / 8 ≤ t ^ 2 / h ^ 2 := by
  have hs8 : 0 < Real.sqrt 8 := by positivity
  have hsq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
  rw [div_le_iff₀ hs8, le_div_iff₀ (by positivity)]
  constructor
  · intro h1
    have := pow_le_pow_left₀ hh.le h1 2
    rw [mul_pow, hsq] at this
    linarith
  · intro h1
    have h2 : h ^ 2 ≤ (t * Real.sqrt 8) ^ 2 := by rw [mul_pow, hsq]; linarith
    exact (pow_le_pow_iff_left₀ hh.le (by positivity) two_ne_zero).1 h2

/-! ## `prop:full-mehrstellen-cascade` -/

/-- **`prop:full-mehrstellen-cascade`, the algebra and the signs.** For `h > 0`, every integer
`γ ≥ 0`: `Λ^M_t` has transfer `(1 + t²D^*)^{-γ}`, `Λ^M_{s,t}` (`0 ≤ s < t`) has transfer
`((1 + s²D^*)/(1 + t²D^*))^γ`; `Λ^M_{0,t} = Λ^M_t`; `Λ^M_{r,t} = Λ^M_{s,t} * Λ^M_{r,s}` for
`0 ≤ r < s < t`; and for `t ≥ h/√8`, `Λ^M_t` and every `Λ^M_{s,t}`, `0 ≤ s < t`, are
probabilities. -/
theorem full_mehrstellen_cascade {h : ℝ} (hh : 0 < h) (γ : ℕ) :
    (∀ t : ℝ, 0 < t → ∀ ω : Fin 2 → ℝ, gridFourier (mehrstellenFamily h t γ) (h • ω) =
        ((((1 + t ^ 2 * mehrstellenSymbol h ω) ^ γ)⁻¹ : ℝ) : ℂ)) ∧
      (∀ s t : ℝ, 0 ≤ s → s < t → ∀ ω : Fin 2 → ℝ,
        gridFourier (mehrstellenIncrement h γ s t) (h • ω) =
          ((((1 + s ^ 2 * mehrstellenSymbol h ω) / (1 + t ^ 2 * mehrstellenSymbol h ω)) ^ γ :
            ℝ) : ℂ)) ∧
      (∀ t : ℝ, 0 < t → mehrstellenIncrement h γ 0 t = mehrstellenFamily h t γ) ∧
      (∀ r s t : ℝ, 0 ≤ r → r < s → s < t →
        mehrstellenIncrement h γ r t =
          kconv (mehrstellenIncrement h γ s t) (mehrstellenIncrement h γ r s)) ∧
      ∀ t : ℝ, h / Real.sqrt 8 ≤ t → IsProbKernel (mehrstellenFamily h t γ) ∧
        ∀ s : ℝ, 0 ≤ s → s < t → IsProbKernel (mehrstellenIncrement h γ s t) := by
  refine ⟨fun t ht ω => ?_, fun s t hs hst ω => ?_, fun t ht => ?_, fun r s t hr hrs hst => ?_,
    fun t ht => ?_⟩
  · rw [mehrstellenFamily, gridFourier_kpow (summable_mehrstellenKernel hh ht),
      (full_mehrstellen_1 hh ht).2.2.2.2.2.2.2.2.2.2 ω]
    push_cast
    rw [inv_pow]
  · have ht : 0 < t := lt_of_le_of_lt hs hst
    rw [mehrstellenIncrement_eq, gridFourier_kpow (summable_mehrMix hh ht),
      gridFourier_mehrMix hh ht]
    push_cast
    ring
  · rw [mehrstellenIncrement_eq, mehrstellenFamily]
    congr 1
    funext n
    simp [mehrMix]
  · have hs : 0 < s := lt_of_le_of_lt hr hrs
    have ht : 0 < t := hs.trans hst
    rw [mehrstellenIncrement_eq, mehrstellenIncrement_eq, mehrstellenIncrement_eq,
      kpow_kconv (summable_mehrMix hh ht) (summable_mehrMix hh hs), mehrMix_kconv hh hr hrs hst]
  · have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have hK : IsProbKernel (mehrstellenKernel h t) :=
      (positivity_threshold hh ht0).1.2 ((threshold_iff hh ht0).1 ht)
    exact ⟨isProbKernel_kpow hK γ, fun s hs hst =>
      isProbKernel_kpow (isProbKernel_mehrMix hh hs hst hK) γ⟩

/-- **`prop:full-mehrstellen-cascade`, invariance.** Convolution with each member and each
increment commutes with the translations of `ℤ²`, and they are invariant under the signed
permutations. -/
theorem full_mehrstellen_cascade_invariance {h : ℝ} (γ : ℕ) :
    (∀ t : ℝ, 0 < t → ∀ (u : Zd 2 → ℝ) (a n : Zd 2),
        kconv (mehrstellenFamily h t γ) (fun m => u (m - a)) n =
          kconv (mehrstellenFamily h t γ) u (n - a)) ∧
      (∀ s t : ℝ, 0 ≤ s → s < t → ∀ (u : Zd 2 → ℝ) (a n : Zd 2),
        kconv (mehrstellenIncrement h γ s t) (fun m => u (m - a)) n =
          kconv (mehrstellenIncrement h γ s t) u (n - a)) ∧
      (∀ t : ℝ, 0 < t → ∀ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
        ∀ n : Zd 2, mehrstellenFamily h t γ (fun i => ε i * n (σ i)) = mehrstellenFamily h t γ n) ∧
      ∀ s t : ℝ, 0 ≤ s → s < t → ∀ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℤ),
        (∀ i, ε i = 1 ∨ ε i = -1) → ∀ n : Zd 2,
          mehrstellenIncrement h γ s t (fun i => ε i * n (σ i)) =
            mehrstellenIncrement h γ s t n := by
  refine ⟨fun t _ u a n => ?_, fun s t _ _ u a n => ?_, fun t _ σ ε hε n => ?_,
    fun s t _ _ σ ε hε n => ?_⟩
  · unfold kconv
    congr 1
    funext m
    rw [sub_right_comm]
  · unfold kconv
    congr 1
    funext m
    rw [sub_right_comm]
  · exact kpow_invariant σ ε hε (mehrstellenKernelNu_invariant σ ε hε _) γ n
  · refine kpow_invariant σ ε hε (fun m => ?_) γ n
    have hk : mehrstellenKernel h t (gmap σ ε m) = mehrstellenKernel h t m :=
      mehrstellenKernelNu_invariant σ ε hε _ m
    change s ^ 2 / t ^ 2 * deltaZ (gmap σ ε m) + (1 - s ^ 2 / t ^ 2) *
        mehrstellenKernel h t (gmap σ ε m) =
      s ^ 2 / t ^ 2 * deltaZ m + (1 - s ^ 2 / t ^ 2) * mehrstellenKernel h t m
    rw [deltaZ_invariant σ ε hε, hk]

/-- **`prop:full-mehrstellen-cascade`, below the threshold.** For `0 < t < h/√8` and `γ = 1` the
kernel is not a probability. -/
theorem full_mehrstellen_cascade_below {h t : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hlt : t < h / Real.sqrt 8) : ¬ IsProbKernel (mehrstellenFamily h t 1) := by
  intro hP
  have e : mehrstellenFamily h t 1 = mehrstellenKernel h t := by
    rw [mehrstellenFamily, kpow, kpow, kconv_deltaZ_left]
  rw [e] at hP
  have h8 := (positivity_threshold hh ht).1.1 hP
  rw [← threshold_iff hh ht] at h8
  linarith

/-! ## The cascade on `{0} ∪ [h/√8, ∞)` (review round 2 of the computation paper, D3) -/

/-- **A cascade on an index set `I ∋ 0`**, `def:exact-cascade` read on `I`: members
`λ_t`, `t ∈ I`, and increments `λ_{s,t}`, `s ≤ t` in `I`, all probability laws on `ℤ^d`, with
`λ_{t,t} = δ₀`, `λ_{0,t} = λ_t` and `λ_{r,t} = λ_{s,t} * λ_{r,s}` for `r ≤ s ≤ t` in `I`. At
`I = [0, ∞)` it is `def:exact-cascade` on `ℤ^d`. -/
def IsGridCascadeOn {d : ℕ} (I : Set ℝ) (fam : ℝ → Zd d → ℝ) (inc : ℝ → ℝ → Zd d → ℝ) : Prop :=
  (∀ t ∈ I, IsProbKernel (fam t)) ∧
    (∀ s ∈ I, ∀ t ∈ I, s ≤ t → IsProbKernel (inc s t)) ∧
    (∀ t ∈ I, inc t t = deltaZ) ∧
    (∀ t ∈ I, inc 0 t = fam t) ∧
    ∀ r ∈ I, ∀ s ∈ I, ∀ t ∈ I, r ≤ s → s ≤ t → inc r t = kconv (inc s t) (inc r s)

/-- The members of `prop:full-mehrstellen-cascade` on `{0} ∪ [h/√8, ∞)`: `Λ^M_0 := δ₀`, and
`Λ^M_t` for `t > 0`. -/
noncomputable def mehrstellenFamilyOn (h : ℝ) (γ : ℕ) (t : ℝ) : Zd 2 → ℝ :=
  if t = 0 then deltaZ else mehrstellenFamily h t γ

/-- The increments of `prop:full-mehrstellen-cascade`: `Λ^M_{t,t} := δ₀`, and `Λ^M_{s,t}` for
`s < t`. -/
noncomputable def mehrstellenIncrementOn (h : ℝ) (γ : ℕ) (s t : ℝ) : Zd 2 → ℝ :=
  if s = t then deltaZ else mehrstellenIncrement h γ s t

/-- **`prop:full-mehrstellen-cascade`, the cascade at and above the threshold.** For `h > 0` and
every integer `γ ≥ 0`, the members `Λ^M_t` and the increments `Λ^M_{s,t}` form a cascade on the
index set `{0} ∪ [h/√8, ∞)`, with `Λ^M_0 = Λ^M_{t,t} = δ₀`; the members and increments named are
those of the node for `t > 0` and `s < t`. -/
theorem full_mehrstellen_cascade_on {h : ℝ} (hh : 0 < h) (γ : ℕ) :
    IsGridCascadeOn ({0} ∪ Set.Ici (h / Real.sqrt 8)) (mehrstellenFamilyOn h γ)
        (mehrstellenIncrementOn h γ) ∧
      (∀ t : ℝ, 0 < t → mehrstellenFamilyOn h γ t = mehrstellenFamily h t γ) ∧
      ∀ s t : ℝ, s < t → mehrstellenIncrementOn h γ s t = mehrstellenIncrement h γ s t := by
  have hpos : 0 < h / Real.sqrt 8 := by positivity
  obtain ⟨-, -, hB, hC, hD⟩ := full_mehrstellen_cascade hh γ
  have hmem : ∀ t : ℝ, t ∈ ({0} ∪ Set.Ici (h / Real.sqrt 8) : Set ℝ) ↔
      t = 0 ∨ h / Real.sqrt 8 ≤ t := fun t => by
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_Ici]
  have hnn : ∀ t ∈ ({0} ∪ Set.Ici (h / Real.sqrt 8) : Set ℝ), 0 ≤ t := fun t ht => by
    rcases (hmem t).1 ht with h0 | h1
    · exact h0.ge
    · exact hpos.le.trans h1
  have hthr : ∀ t ∈ ({0} ∪ Set.Ici (h / Real.sqrt 8) : Set ℝ), t ≠ 0 → h / Real.sqrt 8 ≤ t :=
    fun t ht h0 => ((hmem t).1 ht).resolve_left h0
  refine ⟨⟨fun t ht => ?_, fun s hs t ht hst => ?_, fun t _ => ?_, fun t ht => ?_,
    fun r hr s hs t ht hrs hst => ?_⟩, fun t ht => ?_, fun s t hst => ?_⟩
  · unfold mehrstellenFamilyOn
    split_ifs with h0
    · exact isProbKernel_deltaZ
    · exact (hD t (hthr t ht h0)).1
  · unfold mehrstellenIncrementOn
    split_ifs with he
    · exact isProbKernel_deltaZ
    · have hlt : s < t := lt_of_le_of_ne hst he
      have ht0 : t ≠ 0 := (lt_of_le_of_lt (hnn s hs) hlt).ne'
      exact (hD t (hthr t ht ht0)).2 s (hnn s hs) hlt
  · simp [mehrstellenIncrementOn]
  · unfold mehrstellenIncrementOn mehrstellenFamilyOn
    by_cases h0 : t = 0
    · simp [h0]
    · have ht0 : 0 < t := lt_of_le_of_ne (hnn t ht) (Ne.symm h0)
      rw [if_neg (Ne.symm h0), if_neg h0]
      exact hB t ht0
  · rcases eq_or_lt_of_le hrs with hrs' | hrs'
    · rw [← hrs', show mehrstellenIncrementOn h γ r r = deltaZ by simp [mehrstellenIncrementOn],
        kconv_deltaZ_right]
    · rcases eq_or_lt_of_le hst with hst' | hst'
      · rw [hst', show mehrstellenIncrementOn h γ t t = deltaZ by simp [mehrstellenIncrementOn],
          kconv_deltaZ_left]
      · unfold mehrstellenIncrementOn
        rw [if_neg (hrs'.trans hst').ne, if_neg hst'.ne, if_neg hrs'.ne]
        exact hC r s t (hnn r hr) hrs' hst'
  · unfold mehrstellenFamilyOn
    rw [if_neg ht.ne']
  · unfold mehrstellenIncrementOn
    rw [if_neg hst.ne]

end Pyramids
