/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.FullMehrstellenCascade
import Pyramids.Helmholtz.MehrstellenSplitting

/-!
# `prop:positivity-threshold-onset`: the onset of negativity recedes at the threshold

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:positivity-threshold-onset`. Wave 2d: the
declaration moved here from `PyramidsSkeleton.Ch05Helmholtz`, its statement unchanged.

## The route

The printed one.

* **The first sentence** holds by the definition `κ^M_{h,t} := κ^M_{(t²/h²)}`.
* **The least `n₀`** exists for `0 < ν < 1/8` because every large even axis coefficient is
  negative (`mehrstellenKernelNu_axis_neg`, from `prop:positivity-threshold`'s proof).
* **Positivity at the threshold.** At `ν = 1/8` the kernel `P` of `lem:mehrstellen-splitting` is
  nonnegative, with weight `0` on the axes and a positive weight at `(1, ±1)`. So
  `P^{*2j}(2j, 0) ≥ (P(1,1)P(1,-1))^j > 0`, through the path of alternating diagonal steps, and
  `κ^M_{(1/8)}(n, 0) ≥ α_0⁻¹P^{*n}(n, 0)·(2/3) > 0` for even `n`, all terms of the Neumann series
  and of the convolution with `B` being nonnegative.
* **Continuity.** For `ν > 0`, `4π² κ^M_{(ν)}(n) = ∫_{[-π,π]²} (1 + νΦ^*(θ))⁻¹ e^{-i⟨n,θ⟩} dθ`
  (the coefficient formula `integral_gridFourier_mul_exp` and the transfer of
  `prop:full-mehrstellen`(1)). The integrand, with `|ν|` for `ν`, is jointly continuous, so the
  integral is continuous in `ν` (the parametric integral over a compact set), which is the
  dominated convergence of the printed proof.
* **The limit.** For each `M` there is a left neighbourhood of `1/8` on which every even axis site
  `2 ≤ n ≤ M` is positive; there `n₀(ν) > M`, since `κ^M(n₀(ν), 0) < 0`.
-/

set_option linter.unusedSectionVars false

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter Complex
open scoped Topology

/-! ## The kernel at `ν > 0` -/

theorem mehrstellenKernel_one_sqrt {ν : ℝ} (hν : 0 < ν) :
    mehrstellenKernel 1 (Real.sqrt ν) = mehrstellenKernelNu ν := by
  rw [mehrstellenKernel, Real.sq_sqrt hν.le, one_pow, div_one]

theorem summable_mehrstellenKernelNu {ν : ℝ} (hν : 0 < ν) : Summable (mehrstellenKernelNu ν) := by
  rw [← mehrstellenKernel_one_sqrt hν]
  exact summable_mehrstellenKernel one_pos (Real.sqrt_pos.2 hν)

/-- `κ̂^M_{(ν)}(θ) = (1 + νΦ^*(θ))⁻¹`, with `Φ^* = D^*` at `h = 1`. -/
theorem gridFourier_mehrstellenKernelNu_phase {ν : ℝ} (hν : 0 < ν) (θ : Fin 2 → ℝ) :
    gridFourier (mehrstellenKernelNu ν) θ = (((1 + ν * mehrstellenSymbol 1 θ)⁻¹ : ℝ) : ℂ) := by
  have h := (full_mehrstellen_1 one_pos (Real.sqrt_pos.2 hν)).2.2.2.2.2.2.2.2.2.2 θ
  rw [one_smul, mehrstellenKernel_one_sqrt hν, Real.sq_sqrt hν.le] at h
  exact h

theorem continuous_mehrstellenSymbol_one :
    Continuous (fun θ : Fin 2 → ℝ => mehrstellenSymbol 1 θ) := by
  have e : (fun θ : Fin 2 → ℝ => mehrstellenSymbol 1 θ) = fun θ => ninePointSymbol 1 θ /
      (2 / 3 + (Real.cos (1 * θ 0) + Real.cos (1 * θ 1)) / 6) := by
    funext θ
    rw [mehrstellenSymbol, one_sub_fivePoint one_pos]
  rw [e]
  refine Continuous.div (by unfold ninePointSymbol; fun_prop) (by fun_prop) fun θ => ?_
  have := Real.neg_one_le_cos (1 * θ 0)
  have := Real.neg_one_le_cos (1 * θ 1)
  linarith

/-- **The axis coefficient is continuous in `ν > 0`**: `κ^M_{(ν)}(n) = g(ν)` for a continuous
`g`. -/
theorem exists_continuous_mehrstellenKernelNu (n : Zd 2) :
    ∃ g : ℝ → ℝ, Continuous g ∧ ∀ ν : ℝ, 0 < ν → mehrstellenKernelNu ν n = g ν := by
  set S := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi) with hS
  set f : ℝ → (Fin 2 → ℝ) → ℂ := fun ν θ =>
    (((1 + |ν| * mehrstellenSymbol 1 θ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) with hf
  have hfc : Continuous (Function.uncurry f) := by
    have h1 : Continuous fun p : ℝ × (Fin 2 → ℝ) => (1 + |p.1| * mehrstellenSymbol 1 p.2)⁻¹ := by
      refine Continuous.inv₀ (by
        have := continuous_mehrstellenSymbol_one
        fun_prop) fun p => ?_
      have := mehrstellenSymbol_nonneg one_pos p.2
      positivity
    simp only [hf, Function.uncurry_def]
    exact (Complex.continuous_ofReal.comp h1).mul (by fun_prop)
  have hI := continuous_parametric_integral_of_continuous (μ := volume) hfc
    (isCompact_univ_pi fun _ => isCompact_Icc : IsCompact S)
  have hpi : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  refine ⟨fun ν => (∫ θ in S, f ν θ).re / (4 * Real.pi ^ 2),
    (Complex.continuous_re.comp hI).div_const _, fun ν hν => ?_⟩
  have h := integral_gridFourier_mul_exp (summable_mehrstellenKernelNu hν) n
  simp_rw [gridFourier_mehrstellenKernelNu_phase hν] at h
  have e : ∀ θ, f ν θ = (((1 + ν * mehrstellenSymbol 1 θ)⁻¹ : ℝ) : ℂ) *
      Complex.exp (-(((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) := fun θ => by
    simp only [hf, abs_of_pos hν]
  simp only [e]
  rw [← hS] at h
  rw [h, ← Complex.ofReal_mul, Complex.ofReal_re]
  field_simp

/-! ## Positivity at the threshold -/

theorem vec2_sub (a b c e : ℤ) : (![a, b] : Zd 2) - ![c, e] = ![a - c, b - e] := by
  funext i
  fin_cases i <;> rfl

theorem mehrstellenP_eighth_nonneg (m : Zd 2) : 0 ≤ mehrstellenP (1 / 8) m := by
  have e : (2 / 3 * (1 / 8 : ℝ) - 1 / 12) = 0 := by norm_num
  simp only [mehrstellenP, e, zero_div, zero_mul, zero_add]
  exact mul_nonneg (div_nonneg (by norm_num) (mehrstellenAlpha0_pos (by norm_num)).le)
    (diagInd_nonneg m)

theorem diagInd_one_one : diagInd (![1, 1] : Zd 2) = 1 := by
  simp only [diagInd, Set.indicator_apply, diagNbrs, Set.mem_insert_iff, Set.mem_singleton_iff,
    zd2_eq_iff, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  norm_num

theorem diagInd_one_neg_one : diagInd (![1, -1] : Zd 2) = 1 := by
  simp only [diagInd, Set.indicator_apply, diagNbrs, Set.mem_insert_iff, Set.mem_singleton_iff,
    zd2_eq_iff, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01, zbasis10, zbasis11]
  norm_num

theorem mehrstellenP_eighth_diag_pos {m : Zd 2} (hm : diagInd m = 1) :
    0 < mehrstellenP (1 / 8) m := by
  have e : (2 / 3 * (1 / 8 : ℝ) - 1 / 12) = 0 := by norm_num
  simp only [mehrstellenP, e, zero_div, zero_mul, zero_add, hm, mul_one]
  exact div_pos (by norm_num) (mehrstellenAlpha0_pos (by norm_num))

/-- One step of the convolution power: `A * P (m) ≥ A(i) P(m - i)`. -/
theorem kconv_ge_term {A P : Zd 2 → ℝ} (hA : Summable A) (hP : Summable P) (hA0 : ∀ n, 0 ≤ A n)
    (hP0 : ∀ n, 0 ≤ P n) (m i : Zd 2) : A i * P (m - i) ≤ kconv A P m :=
  (summable_kconv_term hA hP m).le_tsum i fun j _ => mul_nonneg (hA0 j) (hP0 _)

/-- **The diagonal path**: `P^{*2j}(2j, 0) > 0` at `ν = 1/8`. -/
theorem kpow_mehrstellenP_eighth_pos (j : ℕ) :
    0 < kpow (mehrstellenP (1 / 8)) (2 * j) ![2 * (j : ℤ), 0] := by
  set P := mehrstellenP (1 / 8) with hPdef
  have hP0 := mehrstellenP_eighth_nonneg
  have hPs : Summable P :=
    ((hasSum_axisInd.mul_left _).add (hasSum_diagInd.mul_left _)).summable
  induction j with
  | zero => simp [kpow, deltaZ]
  | succ j ih =>
    have e2 : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    rw [e2]
    have hk1 := kconv_ge_term (summable_kpow hPs (2 * j + 1)) hPs (kpow_nonneg hP0 _) hP0
      ![2 * ((j + 1 : ℕ) : ℤ), 0] ![2 * (j : ℤ) + 1, 1]
    have hk2 := kconv_ge_term (summable_kpow hPs (2 * j)) hPs (kpow_nonneg hP0 _) hP0
      ![2 * (j : ℤ) + 1, 1] ![2 * (j : ℤ), 0]
    rw [vec2_sub] at hk1 hk2
    have e3 : (2 * ((j + 1 : ℕ) : ℤ) - (2 * (j : ℤ) + 1)) = 1 := by push_cast; ring
    have e4 : ((0 : ℤ) - 1) = -1 := by norm_num
    have e5 : (2 * (j : ℤ) + 1 - 2 * (j : ℤ)) = 1 := by ring
    have e6 : ((1 : ℤ) - 0) = 1 := by norm_num
    rw [e3, e4] at hk1
    rw [e5, e6] at hk2
    have p1 := mehrstellenP_eighth_diag_pos diagInd_one_one
    have p2 := mehrstellenP_eighth_diag_pos diagInd_one_neg_one
    change 0 < kconv (kpow P (2 * j + 1)) P ![2 * ((j + 1 : ℕ) : ℤ), 0]
    have hk2' : kpow P (2 * j) ![2 * (j : ℤ), 0] * P ![1, 1] ≤ kpow P (2 * j + 1)
        ![2 * (j : ℤ) + 1, 1] := hk2
    have hpos2 : 0 < kpow P (2 * j + 1) ![2 * (j : ℤ) + 1, 1] :=
      lt_of_lt_of_le (mul_pos ih p1) hk2'
    exact lt_of_lt_of_le (mul_pos hpos2 p2) hk1

/-- **Positivity at the threshold**: `κ^M_{(1/8)}(n, 0) > 0` for every even `n`. -/
theorem mehrstellenKernelNu_eighth_pos {n : ℕ} (hn : Even n) :
    0 < mehrstellenKernelNu (1 / 8) ![(n : ℤ), 0] := by
  obtain ⟨j, rfl⟩ := hn
  have hν : Real.sqrt (1 / 8) ^ 2 / 1 ^ 2 = (1 / 8 : ℝ) := by
    rw [Real.sq_sqrt (by norm_num), one_pow, div_one]
  have hsplit := mehrstellen_splitting one_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 8))
  rw [hν] at hsplit
  obtain ⟨-, hPabs, hr, hinvS, -, -, -, hinv0⟩ := hsplit
  have hinv0' := hinv0 le_rfl
  set P := mehrstellenP (1 / 8) with hPdef
  have hP0 := mehrstellenP_eighth_nonneg
  have hPs : Summable P :=
    ((hasSum_axisInd.mul_left _).add (hasSum_diagInd.mul_left _)).summable
  set m : Zd 2 := ![((j + j : ℕ) : ℤ), 0] with hm
  have hm' : m = ![2 * (j : ℤ), 0] := by rw [hm]; push_cast; ring_nf
  -- the Neumann series at `m`
  have hser : kpow P (2 * j) m ≤ ∑' k, kpow P k m := by
    have hrabs : ∑' n, |P n| < 1 := hr
    exact (summable_neumann_at hPs hrabs m).le_tsum (2 * j) fun k _ => kpow_nonneg hP0 k m
  have hpath : 0 < kpow P (2 * j) m := by rw [hm']; exact kpow_mehrstellenP_eighth_pos j
  have hα := mehrstellenAlpha0_pos (by norm_num : (0 : ℝ) ≤ 1 / 8)
  have hinvm : 0 < mehrstellenInverse (1 / 8) m := by
    unfold mehrstellenInverse
    exact mul_pos (inv_pos.2 hα) (lt_of_lt_of_le hpath hser)
  -- the convolution with `B`
  have hB0 : mehrstellenBKernel 0 = 2 / 3 := by
    have ha : axisInd (0 : Zd 2) = 0 := by
      rw [axisInd_eq]
      simp [deltaZ, zd2_eq_iff, zbasis00, zbasis01, zbasis10, zbasis11]
    simp [mehrstellenBKernel, ha, deltaZ]
  have hconv := kconv_ge_term hinvS hasSum_mehrstellenBKernel.summable hinv0'
    isProbKernel_mehrstellenBKernel.1 m m
  rw [sub_self, hB0] at hconv
  change _ ≤ mehrstellenKernelNu (1 / 8) m at hconv
  exact lt_of_lt_of_le (mul_pos hinvm (by norm_num)) hconv

/-! ## `prop:positivity-threshold-onset` -/

/-- **`prop:positivity-threshold-onset`.** `κ^M_t` depends on `h, t` only through `ν_h`; for
`0 < ν < 1/8` the least even `n_0 ≥ 2` with `κ^M(n, 0) < 0` at every even `n ≥ n_0` exists; and
`n_0(ν) → ∞` as `ν` increases to `1/8`. The first conjunct is definitional
(`mehrstellenKernel h t := mehrstellenKernelNu (t²/h²)`); its content, that the operator
`(B - t²Δ_9)⁻¹B` depends only on `ν_h`, is the uniqueness clause of `full_mehrstellen_1`, which
identifies the defined kernel with that operator's (skeleton review 05, item 4). -/
theorem positivity_threshold_onset :
    (∀ h t h' t' : ℝ, 0 < h → 0 < t → 0 < h' → 0 < t' → t ^ 2 / h ^ 2 = t' ^ 2 / h' ^ 2 →
        mehrstellenKernel h t = mehrstellenKernel h' t') ∧
      (∀ ν : ℝ, 0 < ν → ν < 1 / 8 → ∃ n₀ : ℕ, IsLeast {m : ℕ | Even m ∧ 2 ≤ m ∧
        ∀ n : ℕ, Even n → m ≤ n → mehrstellenKernelNu ν ![(n : ℤ), 0] < 0} n₀) ∧
      ∀ n₀ : ℝ → ℕ, (∀ ν : ℝ, 0 < ν → ν < 1 / 8 → IsLeast {m : ℕ | Even m ∧ 2 ≤ m ∧
          ∀ n : ℕ, Even n → m ≤ n → mehrstellenKernelNu ν ![(n : ℤ), 0] < 0} (n₀ ν)) →
        Tendsto n₀ (𝓝[<] (1 / 8)) atTop := by
  classical
  refine ⟨fun h t h' t' _ _ _ _ he => by rw [mehrstellenKernel, mehrstellenKernel, he],
    fun ν hν hν8 => ?_, fun n₀ hn₀ => ?_⟩
  · -- the least element
    obtain ⟨N, hN⟩ := mehrstellenKernelNu_axis_neg hν hν8 (summable_mehrstellenKernelNu hν)
    have hne : ∃ m : ℕ, Even m ∧ 2 ≤ m ∧
        ∀ n : ℕ, Even n → m ≤ n → mehrstellenKernelNu ν ![(n : ℤ), 0] < 0 :=
      ⟨2 * N + 2, ⟨N + 1, by ring⟩, by omega, fun n hn hle => hN n (by omega) hn⟩
    exact ⟨Nat.find hne, Nat.find_spec hne, fun m hm => Nat.find_min' hne hm⟩
  · -- the limit
    rw [tendsto_atTop]
    intro M
    -- continuity at `1/8` for each even site up to `M`
    have hev : ∀ n ∈ Finset.range (M + 1), ∀ᶠ ν in 𝓝[<] (1 / 8 : ℝ),
        Even n → 0 < mehrstellenKernelNu ν ![(n : ℤ), 0] := by
      intro n _
      by_cases hn : Even n
      · obtain ⟨g, hg, hgk⟩ := exists_continuous_mehrstellenKernelNu ![(n : ℤ), 0]
        have hpos : 0 < g (1 / 8) := by
          rw [← hgk _ (by norm_num)]; exact mehrstellenKernelNu_eighth_pos hn
        have h1 : ∀ᶠ ν in 𝓝 (1 / 8 : ℝ), 0 < g ν :=
          (continuousAt_const).eventually_lt hg.continuousAt hpos
        have h2 : ∀ᶠ ν in 𝓝[<] (1 / 8 : ℝ), 0 < ν :=
          Filter.mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8))
            fun ν hν => hν.1
        filter_upwards [nhdsWithin_le_nhds h1, h2] with ν hg' hν' _
        rw [hgk ν hν']
        exact hg'
      · exact Filter.Eventually.of_forall fun _ h => absurd h hn
    have hall := (Filter.eventually_all_finset _).2 hev
    have hlt : ∀ᶠ ν in 𝓝[<] (1 / 8 : ℝ), ν ∈ Ioo 0 (1 / 8) :=
      Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 8)
    filter_upwards [hall, hlt] with ν hν hν'
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨hev0, h2, hneg⟩, -⟩ := hn₀ ν hν'.1 hν'.2
    have hpos := hν (n₀ ν) (Finset.mem_range.2 (by omega)) hev0
    have hneg' := hneg (n₀ ν) hev0 le_rfl
    linarith

end Pyramids
