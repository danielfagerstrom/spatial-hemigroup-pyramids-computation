/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Helmholtz.NinePointFamily
import Pyramids.Helmholtz.NinePointRotation
import Pyramids.Helmholtz.MehrstellenSplitting
import Pyramids.Line.ZConv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# `prop:full-mehrstellen`: the full Mehrstellen scheme

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:full-mehrstellen`. Phase 5, wave 1g.

* **Clause (1).** `B` and `B - t²Δ_9` are convolutions with finitely supported kernels, written as
  sums of point masses (`mehrstellenB_eq_kconv`, `lem:mehrstellen-splitting`). The masses of the
  axis and diagonal indicators are `4` (`hasSum_axisInd`, `hasSum_diagInd`), so `B` and the kernel
  of `B - t²Δ_9` have mass one, and summing `(B - t²Δ_9) * (B - t²Δ_9)⁻¹ = δ₀` gives the inverse
  mass one. Uniqueness of the summable inverse is associativity of convolution of summable
  kernels. `B = (2/3)(δ₀ - S')`, `S' = -(1/8)1_{𝒩_4}`, `‖S'‖₁ = 1/2`, has the summable inverse
  `(3/2)∑ₖ S'^{*k}` (`mehrstellenBInverse`), so `κ^M_t` has the summable inverse
  `B⁻¹ * (B - t²Δ_9)`. Invariance: `1_{𝒩_4} = 4σ` and `1_{diag} = 20σ_9 - 4·1_{𝒩_4}`, both
  invariant, and invariance passes through convolution powers and convolutions. The transfer is
  `B̂/(B - t²Δ_9)^`, with `B̂ = 2/3 + (cos θ₁ + cos θ₂)/6 = 1 - h²D_5/12 ≥ 1/3` and
  `(B - t²Δ_9)^ = B̂ + t²D_9`.
* **Clause (2)**, with `C = 1`. With `A = h²`, `R = |ω|²`: `D_9 = R - AR²/12 + A²P_6/360 + e_9`,
  `|e_9| ≤ A³R⁴/6048` (`prop:nine-point-family-rotation`), and `h²D_5 = AR - A²(ω₁⁴ + ω₂⁴)/12 + E`,
  `0 ≤ E ≤ A³R³/360` (`lem:cosine-bounds`). Then `D_9 - TB`, `T = R + A²(P_6/360 - R(ω₁⁴+ω₂⁴)/144)`,
  is a sum of five remainders, each at most a small multiple of `A³R⁴` when `AR ≤ 1`, in total at
  most `A³R⁴/3`; dividing by `B ≥ 1/3` gives the bound (`mehrstellen_expansion_core`). The polar
  form is `P_6 = r⁶(1 + τ/2)`, `ω₁⁴ + ω₂⁴ = r⁴(1 - τ/2)`, `τ = sin² 2φ`.
* **Clause (3).** `Φ^* = Φ_9/B̂` is the transform of the summable kernel `a := B⁻¹ * L`, `L` the
  kernel with transform `Φ_9` (`ninePhaseKernel`), so its Fourier series converges absolutely to
  it. The integral defining `c_n` is computed by exchanging it with that series
  (`integral_tsum_of_summable_integral_norm`) and `∫_{[-π,π]²} e^{i⟨k,θ⟩} dθ = 4π²[k = 0]`
  (Fubini on the product, `integral_fintype_prod_eq_prod`): `c_n = a(n)`
  (`mehrstellenCoeff_eq`). Then `a(n) = (3/2)∑ₖ (S'^{*k} * L)(n)`, and `S'^{*k}` counts walks:
  `S'^{*k}(n) = (-1/8)^k W_k(n₁ + n₂)W_k(n₁ - n₂)`, `W_k(u)` the number of walks of `k` steps `±1`
  from `0` to `u` (`kpow_mehrstellenBStep`). The tail beyond `K` is at most `10·2^{-K}`
  (`‖S'^{*k}‖₁ ≤ 2^{-k}` and `|L * f| ≤ (20/3) sup|f|`), and the partial sum at `K = 30` is an
  exact rational (`coeffPartial`), compared with the interval ends by `decide +kernel`: the
  kernel evaluates the rational arithmetic, no compiled code is trusted, and the proof rests on
  Lean core only.
-/

namespace Pyramids

open AffineHemigroup
open Complex (I)

/-- `HasSum` transported along equalities of the function and of the value. -/
theorem hasSum_of_eq {α β : Type*} [AddCommMonoid β] [TopologicalSpace β] {f g : α → β}
    {a b : β} (h : HasSum g b) (hf : f = g) (ha : a = b) : HasSum f a := hf ▸ ha ▸ h

/-! ## The indicators -/

theorem hasSum_axisInd : HasSum axisInd 4 := by
  have H := (((hasSum_delta (d := 2) (zbasis 0) 1).add (hasSum_delta (d := 2) (-zbasis 0) 1)).add
    (hasSum_delta (d := 2) (zbasis 1) 1)).add (hasSum_delta (d := 2) (-zbasis 1) 1)
  refine hasSum_of_eq H (funext fun m => ?_) (by norm_num)
  rw [axisInd_eq]; ring

theorem hasSum_diagInd : HasSum diagInd 4 := by
  have H := (((hasSum_delta (d := 2) (zbasis 0 + zbasis 1) 1).add
    (hasSum_delta (d := 2) (zbasis 0 - zbasis 1) 1)).add
    (hasSum_delta (d := 2) (-zbasis 0 + zbasis 1) 1)).add
    (hasSum_delta (d := 2) (-zbasis 0 - zbasis 1) 1)
  refine hasSum_of_eq H (funext fun m => ?_) (by norm_num)
  rw [diagInd_eq]; ring

theorem axisInd_nonneg (n : Zd 2) : 0 ≤ axisInd n :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) n

theorem diagInd_nonneg (n : Zd 2) : 0 ≤ diagInd n :=
  Set.indicator_nonneg (fun _ _ => zero_le_one) n

/-- `1_{𝒩_4} = 4σ`, `σ` the simple random walk step. -/
theorem axisInd_eq_rwStep (n : Zd 2) : axisInd n = 4 * rwStep n := by
  rw [axisInd_eq]
  simp only [rwStep, Fin.sum_univ_two, deltaZ_sub_eq]
  push_cast
  ring

/-- `1_{diag} = 20σ_9 - 4·1_{𝒩_4}`. -/
theorem diagInd_eq_step (n : Zd 2) : diagInd n = 20 * ninePointStep n - 4 * axisInd n := by
  rw [diagInd_eq, ninePointStep_eq, axisInd_eq]
  ring

section Invariance

variable (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
include hε

theorem axisInd_invariant (n : Zd 2) : axisInd (gmap σ ε n) = axisInd n := by
  rw [axisInd_eq_rwStep, axisInd_eq_rwStep, rwStep_invariant σ ε hε]

theorem diagInd_invariant (n : Zd 2) : diagInd (gmap σ ε n) = diagInd n := by
  rw [diagInd_eq_step, diagInd_eq_step, ninePointStep_invariant σ ε hε,
    axisInd_invariant σ ε hε]

theorem mehrstellenP_invariant (ν : ℝ) (n : Zd 2) :
    mehrstellenP ν (gmap σ ε n) = mehrstellenP ν n := by
  unfold mehrstellenP
  rw [axisInd_invariant σ ε hε, diagInd_invariant σ ε hε]

theorem mehrstellenInverse_invariant (ν : ℝ) (n : Zd 2) :
    mehrstellenInverse ν (gmap σ ε n) = mehrstellenInverse ν n := by
  unfold mehrstellenInverse
  simp_rw [kpow_invariant σ ε hε (mehrstellenP_invariant σ ε hε ν)]

theorem mehrstellenBKernel_invariant (n : Zd 2) :
    mehrstellenBKernel (gmap σ ε n) = mehrstellenBKernel n := by
  unfold mehrstellenBKernel
  rw [deltaZ_invariant σ ε hε, axisInd_invariant σ ε hε]

theorem mehrstellenKernelNu_invariant (ν : ℝ) (n : Zd 2) :
    mehrstellenKernelNu ν (gmap σ ε n) = mehrstellenKernelNu ν n :=
  kconv_invariant σ ε hε (mehrstellenInverse_invariant σ ε hε ν)
    (mehrstellenBKernel_invariant σ ε hε) n

end Invariance

/-! ## The kernel of `B` -/

theorem hasSum_mehrstellenBKernel : HasSum mehrstellenBKernel 1 := by
  have H := ((hasSum_delta (d := 2) 0 1).mul_left (2 / 3)).add (hasSum_axisInd.mul_left (1 / 12))
  refine hasSum_of_eq H (funext fun m => ?_) (by norm_num)
  simp only [mehrstellenBKernel, sub_zero]; ring

theorem isProbKernel_mehrstellenBKernel : IsProbKernel mehrstellenBKernel :=
  ⟨fun n => by
    unfold mehrstellenBKernel
    have := axisInd_nonneg n
    have : 0 ≤ deltaZ n := isProbKernel_deltaZ.1 n
    positivity, hasSum_mehrstellenBKernel.summable, hasSum_mehrstellenBKernel.tsum_eq⟩

/-- `B` is the convolution with its kernel, for every input. -/
theorem mehrstellenB_eq_kconv {h : ℝ} (hh : 0 < h) (u : Zd 2 → ℝ) (n : Zd 2) :
    mehrstellenB h u n = kconv mehrstellenBKernel u n := by
  have H := ((((hasSum_delta_mul 0 n u (2 / 3)).add
    (hasSum_delta_mul (zbasis 0) n u (1 / 12))).add
    (hasSum_delta_mul (-zbasis 0) n u (1 / 12))).add
    (hasSum_delta_mul (zbasis 1) n u (1 / 12))).add
    (hasSum_delta_mul (-zbasis 1) n u (1 / 12))
  symm
  refine (hasSum_of_eq H (funext fun m => ?_) ?_).tsum_eq
  · simp only [mehrstellenBKernel, axisInd_eq, sub_zero]
    ring
  · have hh2 : h ^ 2 ≠ 0 := by positivity
    simp only [mehrstellenB, gridLap, Fin.sum_univ_two, sub_zero, sub_neg_eq_add]
    field_simp
    ring

/-! ## The kernel of `B - t²Δ_9` -/

theorem mehrstellenMatrix_eq {ν : ℝ} (hν : 0 ≤ ν) :
    mehrstellenMatrix ν = fun m => mehrstellenAlpha0 ν * (deltaZ m - mehrstellenP ν m) := by
  funext m
  rw [mehrstellen_kernel_eq hν]
  rfl

theorem hasSum_mehrstellenMatrix (ν : ℝ) : HasSum (mehrstellenMatrix ν) 1 := by
  have H := ((((hasSum_delta (d := 2) 0 1).mul_left (2 / 3 + 10 / 3 * ν)).add
    (hasSum_axisInd.mul_left (1 / 12 - 2 / 3 * ν))).sub (hasSum_diagInd.mul_left (1 / 6 * ν)))
  refine hasSum_of_eq H (funext fun m => ?_) (by ring)
  simp only [mehrstellenMatrix, sub_zero]; ring

/-! ## The inverse of `B` -/

/-- The kernel `S' := -(1/8)1_{𝒩_4}`, with `B = (2/3)(δ₀ - S')`. -/
noncomputable def mehrstellenBStep (n : Zd 2) : ℝ := -(1 / 8) * axisInd n

theorem hasSum_abs_mehrstellenBStep : HasSum (fun n => |mehrstellenBStep n|) (1 / 2) := by
  refine hasSum_of_eq (hasSum_axisInd.mul_left (1 / 8)) (funext fun n => ?_) (by norm_num)
  rw [mehrstellenBStep, abs_mul, abs_of_nonneg (axisInd_nonneg n)]
  norm_num

/-- **The summable inverse of `B`**, `(3/2)∑_{k ≥ 0} S'^{*k}`. -/
noncomputable def mehrstellenBInverse (n : Zd 2) : ℝ :=
  3 / 2 * ∑' k : ℕ, kpow mehrstellenBStep k n

theorem summable_mehrstellenBStep : Summable mehrstellenBStep :=
  Summable.of_norm (by simpa only [Real.norm_eq_abs] using
    hasSum_abs_mehrstellenBStep.summable)

theorem tsum_abs_mehrstellenBStep_lt : ∑' n, |mehrstellenBStep n| < 1 := by
  rw [hasSum_abs_mehrstellenBStep.tsum_eq]; norm_num

theorem summable_mehrstellenBInverse : Summable mehrstellenBInverse :=
  (summable_neumann_sum summable_mehrstellenBStep tsum_abs_mehrstellenBStep_lt).mul_left _

theorem kconv_mehrstellenBKernel_inverse :
    kconv mehrstellenBKernel mehrstellenBInverse = deltaZ := by
  rw [← kconv_neumann_inv summable_mehrstellenBStep tsum_abs_mehrstellenBStep_lt]
  funext n
  unfold kconv mehrstellenBInverse
  congr 1
  funext m
  simp only [mehrstellenBKernel, mehrstellenBStep]
  ring

/-! ## Transforms -/

theorem hasSum_fourier_delta (θ : Fin 2 → ℝ) (b : Zd 2) :
    HasSum (fun n => ((deltaZ (n - b) : ℝ) : ℂ) * Complex.exp ((gphase θ n : ℂ) * I))
      (Complex.exp ((gphase θ b : ℂ) * I)) := by
  refine hasSum_of_eq (hasSum_ite_eq b (Complex.exp ((gphase θ b : ℂ) * I)))
    (funext fun n => ?_) rfl
  rw [deltaZ_sub_eq]
  split_ifs with hn
  · rw [hn]; push_cast; ring
  · push_cast; ring

theorem hasSum_fourier_axisInd (θ : Fin 2 → ℝ) :
    HasSum (fun n => ((axisInd n : ℝ) : ℂ) * Complex.exp ((gphase θ n : ℂ) * I))
      ((2 * (Real.cos (θ 0) + Real.cos (θ 1)) : ℝ) : ℂ) := by
  have H := (((hasSum_fourier_delta θ (zbasis 0)).add (hasSum_fourier_delta θ (-zbasis 0))).add
    (hasSum_fourier_delta θ (zbasis 1))).add (hasSum_fourier_delta θ (-zbasis 1))
  refine hasSum_of_eq H (funext fun n => ?_) ?_
  · rw [axisInd_eq]; push_cast; ring
  · simp only [gphase_two, Pi.neg_apply, zbasis00, zbasis01, zbasis10, zbasis11]
    push_cast
    simp only [Complex.cos]
    ring_nf

theorem hasSum_fourier_diagInd (θ : Fin 2 → ℝ) :
    HasSum (fun n => ((diagInd n : ℝ) : ℂ) * Complex.exp ((gphase θ n : ℂ) * I))
      ((4 * (Real.cos (θ 0) * Real.cos (θ 1)) : ℝ) : ℂ) := by
  have H := (((hasSum_fourier_delta θ (zbasis 0 + zbasis 1)).add
    (hasSum_fourier_delta θ (zbasis 0 - zbasis 1))).add
    (hasSum_fourier_delta θ (-zbasis 0 + zbasis 1))).add
    (hasSum_fourier_delta θ (-zbasis 0 - zbasis 1))
  refine hasSum_of_eq H (funext fun n => ?_) ?_
  · rw [diagInd_eq]; push_cast; ring
  · simp only [gphase_two, Pi.neg_apply, Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01,
      zbasis10, zbasis11]
    push_cast
    simp only [Complex.cos]
    ring_nf
    simp only [Complex.exp_add, Complex.exp_sub, Complex.exp_neg]
    ring

theorem hasSum_fourier_deltaZ (θ : Fin 2 → ℝ) :
    HasSum (fun n => ((deltaZ n : ℝ) : ℂ) * Complex.exp ((gphase θ n : ℂ) * I)) 1 := by
  refine hasSum_of_eq (hasSum_fourier_delta θ 0) (funext fun n => by rw [sub_zero]) ?_
  simp [gphase]

/-- `B̂(θ) = 2/3 + (cos θ₁ + cos θ₂)/6`. -/
theorem gridFourier_mehrstellenBKernel (θ : Fin 2 → ℝ) :
    gridFourier mehrstellenBKernel θ =
      ((2 / 3 + (Real.cos (θ 0) + Real.cos (θ 1)) / 6 : ℝ) : ℂ) := by
  rw [gridFourier_eq]
  refine HasSum.tsum_eq ?_
  refine hasSum_of_eq (((hasSum_fourier_deltaZ θ).mul_left (2 / 3 : ℂ)).add
    ((hasSum_fourier_axisInd θ).mul_left (1 / 12 : ℂ))) (funext fun n => ?_) ?_
  · simp only [mehrstellenBKernel]; push_cast; ring
  · push_cast; ring

/-- The transform of the kernel of `B - t²Δ_9`. -/
theorem gridFourier_mehrstellenMatrix (ν : ℝ) (θ : Fin 2 → ℝ) :
    gridFourier (mehrstellenMatrix ν) θ =
      ((2 / 3 + 10 / 3 * ν + (1 / 12 - 2 / 3 * ν) * (2 * (Real.cos (θ 0) + Real.cos (θ 1))) -
        1 / 6 * ν * (4 * (Real.cos (θ 0) * Real.cos (θ 1))) : ℝ) : ℂ) := by
  rw [gridFourier_eq]
  refine HasSum.tsum_eq ?_
  refine hasSum_of_eq ((((hasSum_fourier_deltaZ θ).mul_left ((2 / 3 + 10 / 3 * ν : ℝ) : ℂ)).add
    ((hasSum_fourier_axisInd θ).mul_left ((1 / 12 - 2 / 3 * ν : ℝ) : ℂ))).sub
    ((hasSum_fourier_diagInd θ).mul_left ((1 / 6 * ν : ℝ) : ℂ))) (funext fun n => ?_) ?_
  · simp only [mehrstellenMatrix]; push_cast; ring
  · push_cast; ring

/-! ## Clause (1) -/

/-- **`prop:full-mehrstellen`(1).** `B` is the convolution with the probability kernel
`(2/3)δ₀ + (1/12)∑δ_{±eᵢ}`; `B - t²Δ_9` is the convolution with the kernel of the printed weights,
whose weights off the origin are nonpositive iff `ν_h ≥ 1/8`, that is `ρ ≤ 2√2`; it has the
summable convolution inverse `mehrstellenInverse ν_h`, unique among summable kernels; and
`κ^M_t = (B - t²Δ_9)⁻¹B` is summable, of mass one, invariant under the signed permutations, has a
summable convolution inverse, and has transfer `κ̂^M_t(hω) = (1 + t²D^*(ω))⁻¹`. -/
theorem full_mehrstellen_1 {h t : ℝ} (hh : 0 < h) (ht : 0 < t) :
    IsProbKernel mehrstellenBKernel ∧
      (∀ (u : Zd 2 → ℝ) (n : Zd 2), mehrstellenB h u n = kconv mehrstellenBKernel u n) ∧
      (∀ (u : Zd 2 → ℝ) (n : Zd 2), mehrstellenB h u n - t ^ 2 * ninePointLap h u n =
        kconv (mehrstellenMatrix (t ^ 2 / h ^ 2)) u n) ∧
      ((∀ n : Zd 2, n ≠ 0 → mehrstellenMatrix (t ^ 2 / h ^ 2) n ≤ 0) ↔ 1 / 8 ≤ t ^ 2 / h ^ 2) ∧
      (1 / 8 ≤ t ^ 2 / h ^ 2 ↔ h / t ≤ 2 * Real.sqrt 2) ∧
      (Summable (mehrstellenInverse (t ^ 2 / h ^ 2)) ∧
        kconv (mehrstellenMatrix (t ^ 2 / h ^ 2)) (mehrstellenInverse (t ^ 2 / h ^ 2)) = deltaZ ∧
        ∀ k : Zd 2 → ℝ, Summable k → kconv (mehrstellenMatrix (t ^ 2 / h ^ 2)) k = deltaZ →
          k = mehrstellenInverse (t ^ 2 / h ^ 2)) ∧
      Summable (mehrstellenKernel h t) ∧ ∑' n, mehrstellenKernel h t n = 1 ∧
      (∀ (σ : Equiv.Perm (Fin 2)) (ε : Fin 2 → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) →
        ∀ n : Zd 2, mehrstellenKernel h t (fun i => ε i * n (σ i)) = mehrstellenKernel h t n) ∧
      (∃ k : Zd 2 → ℝ, Summable k ∧ kconv (mehrstellenKernel h t) k = deltaZ) ∧
      ∀ ω : Fin 2 → ℝ, gridFourier (mehrstellenKernel h t) (h • ω) =
        (((1 + t ^ 2 * mehrstellenSymbol h ω)⁻¹ : ℝ) : ℂ) := by
  obtain ⟨hop, -, -, hinvS, hinv, hinv', -, -⟩ := mehrstellen_splitting hh ht
  have hν0 : 0 < t ^ 2 / h ^ 2 := by positivity
  have hmat := mehrstellenMatrix_eq hν0.le
  rw [← hmat] at hop hinv hinv'
  set ν := t ^ 2 / h ^ 2 with hν
  have hMs : Summable (mehrstellenMatrix ν) := (hasSum_mehrstellenMatrix ν).summable
  have hBs := hasSum_mehrstellenBKernel.summable
  have hinv1 : ∑' n, mehrstellenInverse ν n = 1 := by
    have := tsum_kconv hMs hinvS
    rw [hinv, tsum_deltaZ, (hasSum_mehrstellenMatrix ν).tsum_eq, one_mul] at this
    exact this.symm
  have hK : mehrstellenKernel h t = kconv (mehrstellenInverse ν) mehrstellenBKernel := rfl
  have hKs : Summable (mehrstellenKernel h t) := by rw [hK]; exact summable_kconv hinvS hBs
  have hz0 : (zbasis 0 : Zd 2) ≠ 0 := fun e => by
    have := congrFun e 0
    simp at this
  refine ⟨isProbKernel_mehrstellenBKernel, fun u n => mehrstellenB_eq_kconv hh u n, hop, ?_, ?_,
    ⟨hinvS, hinv, ?_⟩, hKs, ?_, ?_, ?_, ?_⟩
  · -- the signs off the origin
    constructor
    · intro hneg
      have := hneg (zbasis 0) hz0
      have hd : deltaZ (zbasis 0 : Zd 2) = 0 := by simp [deltaZ, hz0]
      simp only [mehrstellenMatrix, axisInd_zbasis0, diagInd_zbasis0, hd] at this
      linarith
    · intro h8 n hn
      have hd : deltaZ n = 0 := by simp [deltaZ, hn]
      simp only [mehrstellenMatrix, hd]
      have := axisInd_nonneg n
      have := diagInd_nonneg n
      have : (1 / 12 - 2 / 3 * ν) * axisInd n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (axisInd_nonneg n)
      have : 0 ≤ 1 / 6 * ν * diagInd n := by positivity
      linarith
  · -- `ν_h ≥ 1/8` iff `ρ ≤ 2√2`
    have hρ : 0 < h / t := by positivity
    have hs : (0 : ℝ) ≤ 2 * Real.sqrt 2 := by positivity
    have hsq : (2 * Real.sqrt 2) ^ 2 = 8 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [← pow_le_pow_iff_left₀ hρ.le hs (by norm_num : (2 : ℕ) ≠ 0), hsq]
    have e : (h / t) ^ 2 = 1 / ν := by rw [hν]; field_simp
    rw [e, one_div_le hν0 (by norm_num)]
  · -- uniqueness of the inverse
    intro k hk hMk
    calc k = kconv deltaZ k := (kconv_deltaZ_left k).symm
      _ = kconv (kconv (mehrstellenInverse ν) (mehrstellenMatrix ν)) k := by rw [hinv']
      _ = kconv (mehrstellenInverse ν) (kconv (mehrstellenMatrix ν) k) := kconv_assoc hinvS hMs hk
      _ = mehrstellenInverse ν := by rw [hMk, kconv_deltaZ_right]
  · -- mass one
    rw [hK, tsum_kconv hinvS hBs, hinv1, hasSum_mehrstellenBKernel.tsum_eq, one_mul]
  · -- invariance
    intro σ ε hε n
    exact mehrstellenKernelNu_invariant σ ε hε ν n
  · -- the summable inverse `B⁻¹ * (B - t²Δ_9)`
    refine ⟨kconv mehrstellenBInverse (mehrstellenMatrix ν),
      summable_kconv summable_mehrstellenBInverse hMs, ?_⟩
    rw [hK, kconv_assoc hinvS hBs (summable_kconv summable_mehrstellenBInverse hMs),
      ← kconv_assoc hBs summable_mehrstellenBInverse hMs, kconv_mehrstellenBKernel_inverse,
      kconv_deltaZ_left, hinv']
  · -- the transfer
    intro ω
    have hθ : ∀ i, (h • ω) i = h * ω i := fun i => by simp
    have hprod := gridFourier_kconv hMs hinvS (h • ω)
    rw [hinv, gridFourier_deltaZ, gridFourier_mehrstellenMatrix] at hprod
    rw [hK, gridFourier_kconv hinvS hBs, gridFourier_mehrstellenBKernel, hθ, hθ]
    rw [hθ, hθ] at hprod
    set c0 := Real.cos (h * ω 0)
    set c1 := Real.cos (h * ω 1)
    set b := 2 / 3 + (c0 + c1) / 6 with hb
    set m := 2 / 3 + 10 / 3 * ν + (1 / 12 - 2 / 3 * ν) * (2 * (c0 + c1)) -
      1 / 6 * ν * (4 * (c0 * c1)) with hm
    have hc0 := Real.neg_one_le_cos (h * ω 0)
    have hc1 := Real.neg_one_le_cos (h * ω 1)
    have hb0 : 1 / 3 ≤ b := by rw [hb]; linarith
    have hh2 : h ^ 2 ≠ 0 := by positivity
    have hD9 : t ^ 2 * ninePointSymbol h ω = m - b := by
      simp only [ninePointSymbol, hm, hb, hν, c0, c1]
      field_simp
      ring
    have hD5 : 1 - h ^ 2 / 12 * fivePointSymbol h ω = b := by
      simp only [fivePointSymbol, gridSymbol, Fin.sum_univ_two, hθ, hb, c0, c1]
      field_simp
      ring
    have hmb : b ≤ m := by
      have := mul_nonneg (sq_nonneg t) (ninePointSymbol_nonneg hh.ne' ω)
      linarith
    have hm0 : 0 < m := by linarith
    have hinvhat : gridFourier (mehrstellenInverse ν) (h • ω) = ((m : ℝ) : ℂ)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod.symm
    rw [hinvhat, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1
    rw [mehrstellenSymbol, hD5, ← mul_div_assoc, hD9]
    field_simp
    ring_nf
    field_simp

/-! ## Clause (2) -/

/-- `h²D_5 = g(hω₁) + g(hω₂)`. -/
theorem fivePointSymbol_mul_sq {h : ℝ} (hh : 0 < h) (ω : Fin 2 → ℝ) :
    h ^ 2 * fivePointSymbol h ω = gcos (h * ω 0) + gcos (h * ω 1) := by
  have hh2 : h ^ 2 ≠ 0 := by positivity
  simp only [fivePointSymbol, gridSymbol, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, gcos]
  field_simp

/-- **The algebra of clause (2)**: with `A = h²`, `R = |ω|²`, `q = ω₁⁴ + ω₂⁴`, `P = P_6(ω)`,
`D_9 = R - AR²/12 + A²P/360 + e_9` and `B = 1 - (AR - A²q/12 + E)/12`, where `|e_9| ≤ A³R⁴/6048`,
`0 ≤ E ≤ A³R³/360` and `AR ≤ 1`, the quotient `D_9/B` is within `A³R⁴` of
`R + A²(P/360 - Rq/144)`. -/
theorem mehrstellen_expansion_core {A R q P e9 E : ℝ} (hA0 : 0 < A) (hR0 : 0 ≤ R) (hq0 : 0 ≤ q)
    (hqR : q ≤ R ^ 2) (hP0 : 0 ≤ P) (hPR : P ≤ 3 / 2 * R ^ 3) (hAR : A * R ≤ 1)
    (he9 : |e9| ≤ A ^ 3 * R ^ 4 / 6048) (hE0 : 0 ≤ E) (hE1 : E ≤ A ^ 3 * R ^ 3 / 360)
    (hB : 1 / 3 ≤ 1 - (A * R - A ^ 2 * q / 12 + E) / 12) :
    |(R - A * R ^ 2 / 12 + A ^ 2 * P / 360 + e9) / (1 - (A * R - A ^ 2 * q / 12 + E) / 12) -
        (R + A ^ 2 * (P / 360 - R * q / 144))| ≤ A ^ 3 * R ^ 4 := by
  set B := 1 - (A * R - A ^ 2 * q / 12 + E) / 12 with hBdef
  set Q := P / 360 - R * q / 144 with hQdef
  have hR3 : 0 ≤ R ^ 3 := by positivity
  have hRq : R * q ≤ R ^ 3 := by
    calc R * q ≤ R * R ^ 2 := mul_le_mul_of_nonneg_left hqR hR0
      _ = R ^ 3 := by ring
  have hRq0 : 0 ≤ R * q := mul_nonneg hR0 hq0
  have hQl : -(R ^ 3 / 90) ≤ Q := by rw [hQdef]; linarith
  have hQu : Q ≤ R ^ 3 / 90 := by rw [hQdef]; linarith
  have key : (R - A * R ^ 2 / 12 + A ^ 2 * P / 360 + e9) - (R + A ^ 2 * Q) * B =
      e9 + R * E / 12 + A ^ 3 * R / 12 * Q - A ^ 4 * q / 144 * Q + A ^ 2 * E / 12 * Q := by
    rw [hBdef, hQdef]; ring
  obtain ⟨he9l, he9u⟩ := abs_le.1 he9
  have hA3R : 0 ≤ A ^ 3 * R / 12 := by positivity
  have t3l := mul_le_mul_of_nonneg_left hQl hA3R
  have t3u := mul_le_mul_of_nonneg_left hQu hA3R
  have hA4q : 0 ≤ A ^ 4 * q / 144 := by positivity
  have t4l := mul_le_mul_of_nonneg_left hQl hA4q
  have t4u := mul_le_mul_of_nonneg_left hQu hA4q
  have hA2E : 0 ≤ A ^ 2 * E / 12 := by positivity
  have t5l := mul_le_mul_of_nonneg_left hQl hA2E
  have t5u := mul_le_mul_of_nonneg_left hQu hA2E
  have t2 : R * E / 12 ≤ A ^ 3 * R ^ 4 / 4320 := by
    have := mul_le_mul_of_nonneg_left hE1 hR0
    have e : R * (A ^ 3 * R ^ 3 / 360) = A ^ 3 * R ^ 4 / 360 := by ring
    linarith
  have t2' : 0 ≤ R * E / 12 := by positivity
  have hA3R4 : 0 ≤ A ^ 3 * R ^ 4 := by positivity
  have p3 : A ^ 3 * R / 12 * (R ^ 3 / 90) = A ^ 3 * R ^ 4 / 1080 := by ring
  have p4 : A ^ 4 * q / 144 * (R ^ 3 / 90) ≤ A ^ 3 * R ^ 4 / 12960 := by
    have h1 : A ^ 4 * R ^ 3 * q ≤ A ^ 4 * R ^ 3 * R ^ 2 :=
      mul_le_mul_of_nonneg_left hqR (by positivity)
    have h2 : A ^ 3 * R ^ 4 * (A * R) ≤ A ^ 3 * R ^ 4 * 1 := mul_le_mul_of_nonneg_left hAR hA3R4
    have e1 : A ^ 4 * q / 144 * (R ^ 3 / 90) = A ^ 4 * R ^ 3 * q / 12960 := by ring
    have e2 : A ^ 4 * R ^ 3 * R ^ 2 = A ^ 3 * R ^ 4 * (A * R) := by ring
    rw [e1]
    linarith
  have p5 : A ^ 2 * E / 12 * (R ^ 3 / 90) ≤ A ^ 3 * R ^ 4 / 388800 := by
    have h1 : A ^ 2 * R ^ 3 * E ≤ A ^ 2 * R ^ 3 * (A ^ 3 * R ^ 3 / 360) :=
      mul_le_mul_of_nonneg_left hE1 (by positivity)
    have hAR0 : 0 ≤ A * R := by positivity
    have hAR2 : (A * R) ^ 2 ≤ 1 := by
      calc (A * R) ^ 2 = (A * R) * (A * R) := by ring
        _ ≤ 1 * 1 := mul_le_mul hAR hAR hAR0 zero_le_one
        _ = 1 := by ring
    have h2 : A ^ 3 * R ^ 4 * (A * R) ^ 2 ≤ A ^ 3 * R ^ 4 * 1 :=
      mul_le_mul_of_nonneg_left hAR2 hA3R4
    have e1 : A ^ 2 * E / 12 * (R ^ 3 / 90) = A ^ 2 * R ^ 3 * E / 1080 := by ring
    have e2 : A ^ 2 * R ^ 3 * (A ^ 3 * R ^ 3 / 360) = A ^ 3 * R ^ 4 * (A * R) ^ 2 / 360 := by ring
    rw [e1]
    linarith
  have hbound : |(R - A * R ^ 2 / 12 + A ^ 2 * P / 360 + e9) - (R + A ^ 2 * Q) * B| ≤
      A ^ 3 * R ^ 4 / 3 := by
    rw [key, abs_le]
    constructor <;> linarith
  have hB0 : 0 < B := by linarith
  have e : (R - A * R ^ 2 / 12 + A ^ 2 * P / 360 + e9) / B - (R + A ^ 2 * Q) =
      ((R - A * R ^ 2 / 12 + A ^ 2 * P / 360 + e9) - (R + A ^ 2 * Q) * B) / B := by
    field_simp
  rw [e, abs_div, abs_of_pos hB0, div_le_iff₀ hB0]
  have := mul_le_mul_of_nonneg_left hB hA3R4
  linarith

/-- **`prop:full-mehrstellen`(2).** There is `C` such that for every `h > 0` and every
`ω = r(cos φ, sin φ)` with `hr ≤ 1`,
`|D^*(ω) - r² - h⁴r⁶(-1/240 + (7/1440) sin² 2φ)| ≤ Ch⁶r⁸`. -/
theorem full_mehrstellen_2 :
    ∃ C : ℝ, ∀ h : ℝ, 0 < h → ∀ r φ : ℝ, 0 ≤ r → h * r ≤ 1 →
      |mehrstellenSymbol h ![r * Real.cos φ, r * Real.sin φ] - r ^ 2 -
          h ^ 4 * r ^ 6 * (-(1 / 240) + 7 / 1440 * Real.sin (2 * φ) ^ 2)| ≤
        C * h ^ 6 * r ^ 8 := by
  refine ⟨1, fun h hh r φ hr hhr => ?_⟩
  have hsc := Real.sin_sq_add_cos_sq φ
  have hω0 : (![r * Real.cos φ, r * Real.sin φ] : Fin 2 → ℝ) 0 = r * Real.cos φ := rfl
  have hω1 : (![r * Real.cos φ, r * Real.sin φ] : Fin 2 → ℝ) 1 = r * Real.sin φ := rfl
  generalize hωdef : (![r * Real.cos φ, r * Real.sin φ] : Fin 2 → ℝ) = ω at hω0 hω1 ⊢
  have hR : ω 0 ^ 2 + ω 1 ^ 2 = r ^ 2 := by
    rw [hω0, hω1]; linear_combination r ^ 2 * hsc
  have hq : ω 0 ^ 4 + ω 1 ^ 4 = r ^ 4 * (1 - Real.sin (2 * φ) ^ 2 / 2) := by
    rw [hω0, hω1, Real.sin_two_mul]
    linear_combination r ^ 4 * (Real.sin φ ^ 2 + Real.cos φ ^ 2 + 1) * hsc
  have hP : sexticP6 ω = r ^ 6 * (1 + Real.sin (2 * φ) ^ 2 / 2) := by
    rw [← hωdef]; exact (nine_point_family_rotation hh).1 r φ
  have hq0 : 0 ≤ ω 0 ^ 4 + ω 1 ^ 4 := by positivity
  have hqR : ω 0 ^ 4 + ω 1 ^ 4 ≤ (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 := by
    have : 0 ≤ 2 * ω 0 ^ 2 * ω 1 ^ 2 := by positivity
    have e : (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 = ω 0 ^ 4 + ω 1 ^ 4 + 2 * ω 0 ^ 2 * ω 1 ^ 2 := by ring
    linarith
  have hP0 : 0 ≤ sexticP6 ω := by unfold sexticP6; positivity
  have hAR : h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) ≤ 1 := by
    rw [hR, ← mul_pow]
    have : 0 ≤ h * r := by positivity
    calc (h * r) ^ 2 = (h * r) * (h * r) := by ring
      _ ≤ 1 * 1 := mul_le_mul hhr hhr this zero_le_one
      _ = 1 := by ring
  -- the nine-point symbol
  have he9 := (nine_point_family_rotation hh).2.2.1 ω
  -- the five-point symbol
  have h5 := fivePointSymbol_mul_sq hh ω
  obtain ⟨-, ⟨a1, b1⟩, -⟩ := cosine_bounds (h * ω 0)
  obtain ⟨-, ⟨a2, b2⟩, -⟩ := cosine_bounds (h * ω 1)
  set E := (gcos (h * ω 0) - (h * ω 0) ^ 2 + (h * ω 0) ^ 4 / 12) +
    (gcos (h * ω 1) - (h * ω 1) ^ 2 + (h * ω 1) ^ 4 / 12) with hEdef
  have hE1 : E ≤ (h ^ 2) ^ 3 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 / 360 := by
    have h6 : ω 0 ^ 6 + ω 1 ^ 6 ≤ (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 := by
      have : 0 ≤ 3 * ω 0 ^ 4 * ω 1 ^ 2 + 3 * ω 0 ^ 2 * ω 1 ^ 4 := by positivity
      have e : (ω 0 ^ 2 + ω 1 ^ 2) ^ 3 =
          ω 0 ^ 6 + ω 1 ^ 6 + (3 * ω 0 ^ 4 * ω 1 ^ 2 + 3 * ω 0 ^ 2 * ω 1 ^ 4) := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ (h ^ 2) ^ 3 / 360)
    have e : (h * ω 0) ^ 6 / 360 + (h * ω 1) ^ 6 / 360 =
        (h ^ 2) ^ 3 / 360 * (ω 0 ^ 6 + ω 1 ^ 6) := by ring
    linarith
  have hB : 1 / 3 ≤ 1 - (h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) - (h ^ 2) ^ 2 * (ω 0 ^ 4 + ω 1 ^ 4) / 12 +
      E) / 12 := by
    have g1 : gcos (h * ω 0) ≤ 4 := by unfold gcos; linarith [Real.neg_one_le_cos (h * ω 0)]
    have g2 : gcos (h * ω 1) ≤ 4 := by unfold gcos; linarith [Real.neg_one_le_cos (h * ω 1)]
    have e : h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) - (h ^ 2) ^ 2 * (ω 0 ^ 4 + ω 1 ^ 4) / 12 + E =
        gcos (h * ω 0) + gcos (h * ω 1) := by rw [hEdef]; ring
    rw [e]; linarith
  have core := mehrstellen_expansion_core (A := h ^ 2) (R := ω 0 ^ 2 + ω 1 ^ 2)
    (q := ω 0 ^ 4 + ω 1 ^ 4) (P := sexticP6 ω)
    (e9 := ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) + h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 -
      h ^ 4 / 360 * sexticP6 ω) (E := E) (by positivity) (by positivity) hq0 hqR hP0
    (sexticP6_le ω) hAR (by
      calc _ ≤ h ^ 6 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 / 6048 := he9
        _ = _ := by ring) (by rw [hEdef]; linarith) hE1 hB
  have hnum : ninePointSymbol h ω = (ω 0 ^ 2 + ω 1 ^ 2) - h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 / 12 +
      (h ^ 2) ^ 2 * sexticP6 ω / 360 + (ninePointSymbol h ω - (ω 0 ^ 2 + ω 1 ^ 2) +
        h ^ 2 / 12 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 2 - h ^ 4 / 360 * sexticP6 ω) := by ring
  have hden : 1 - h ^ 2 / 12 * fivePointSymbol h ω = 1 - (h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) -
      (h ^ 2) ^ 2 * (ω 0 ^ 4 + ω 1 ^ 4) / 12 + E) / 12 := by
    have e : h ^ 2 * (ω 0 ^ 2 + ω 1 ^ 2) - (h ^ 2) ^ 2 * (ω 0 ^ 4 + ω 1 ^ 4) / 12 + E =
        h ^ 2 * fivePointSymbol h ω := by rw [h5, hEdef]; ring
    rw [e]; ring
  have hsym : mehrstellenSymbol h ω =
      ninePointSymbol h ω / (1 - h ^ 2 / 12 * fivePointSymbol h ω) := rfl
  rw [hsym, hden]
  conv_lhs => rw [hnum]
  have htarget : r ^ 2 + h ^ 4 * r ^ 6 * (-(1 / 240) + 7 / 1440 * Real.sin (2 * φ) ^ 2) =
      (ω 0 ^ 2 + ω 1 ^ 2) + (h ^ 2) ^ 2 * (sexticP6 ω / 360 -
        (ω 0 ^ 2 + ω 1 ^ 2) * (ω 0 ^ 4 + ω 1 ^ 4) / 144) := by
    rw [hP, hq, hR]; ring
  have hfinal : 1 * h ^ 6 * r ^ 8 = (h ^ 2) ^ 3 * (ω 0 ^ 2 + ω 1 ^ 2) ^ 4 := by rw [hR]; ring
  rw [sub_sub, htarget, hfinal]
  exact core

/-! ## Clause (3): the Fourier coefficients of `Φ^*` -/

section ClauseThree

open MeasureTheory

/-- `∫_{[-π,π]²} e^{i⟨k,θ⟩} dθ = 4π²[k = 0]`. -/
theorem integral_square_exp (k : Zd 2) :
    ∫ θ in Set.univ.pi (fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi),
        Complex.exp (((∑ i, (k i : ℝ) * θ i : ℝ) : ℂ) * I) =
      if k = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ) else 0 := by
  have e : ∀ θ : Fin 2 → ℝ, Complex.exp (((∑ i, (k i : ℝ) * θ i : ℝ) : ℂ) * I) =
      ∏ i, Complex.exp ((((k i : ℝ) * θ i : ℝ) : ℂ) * I) := fun θ => by
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [e]
  rw [volume_pi, Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i x => Complex.exp ((((k i : ℝ) * x : ℝ) : ℂ) * I))]
  simp only [Fin.prod_univ_two]
  rw [integral_Icc_exp_int, integral_Icc_exp_int]
  have hk : k = 0 ↔ k 0 = 0 ∧ k 1 = 0 := by
    rw [zd2_eq_iff]; simp
  by_cases h0 : k 0 = 0 <;> by_cases h1 : k 1 = 0 <;> simp [h0, h1, hk]
  ring

/-! ## The kernel of `Φ_9` and the coefficient kernel -/

/-- **The kernel `L` with transform `Φ_9`**: `10/3` at `0`, `-2/3` at each `±eᵢ`, `-1/6` at each
`±e₁ ± e₂`. -/
noncomputable def ninePhaseKernel (n : Zd 2) : ℝ :=
  10 / 3 * deltaZ n - 2 / 3 * axisInd n - 1 / 6 * diagInd n

theorem hasSum_ninePhaseKernel : HasSum ninePhaseKernel 0 := by
  have H := (((hasSum_delta (d := 2) 0 1).mul_left (10 / 3)).sub
    (hasSum_axisInd.mul_left (2 / 3))).sub (hasSum_diagInd.mul_left (1 / 6))
  refine hasSum_of_eq H (funext fun m => ?_) (by norm_num)
  simp only [ninePhaseKernel, sub_zero]; ring

theorem summable_ninePhaseKernel : Summable ninePhaseKernel := hasSum_ninePhaseKernel.summable

theorem gridFourier_ninePhaseKernel (θ : Fin 2 → ℝ) :
    gridFourier ninePhaseKernel θ = (ninePointPhase θ : ℂ) := by
  rw [gridFourier_eq]
  refine HasSum.tsum_eq ?_
  refine hasSum_of_eq ((((hasSum_fourier_deltaZ θ).mul_left (10 / 3 : ℂ)).sub
    ((hasSum_fourier_axisInd θ).mul_left (2 / 3 : ℂ))).sub
    ((hasSum_fourier_diagInd θ).mul_left (1 / 6 : ℂ))) (funext fun n => ?_) ?_
  · simp only [ninePhaseKernel]; push_cast; ring
  · simp only [ninePointPhase]; push_cast; ring

theorem gridFourier_mehrstellenBInverse (θ : Fin 2 → ℝ) :
    gridFourier mehrstellenBInverse θ =
      (((2 / 3 + (Real.cos (θ 0) + Real.cos (θ 1)) / 6)⁻¹ : ℝ) : ℂ) := by
  have h := gridFourier_kconv hasSum_mehrstellenBKernel.summable summable_mehrstellenBInverse θ
  rw [kconv_mehrstellenBKernel_inverse, gridFourier_deltaZ, gridFourier_mehrstellenBKernel] at h
  rw [Complex.ofReal_inv]
  exact eq_inv_of_mul_eq_one_right h.symm

/-- **The kernel of the coefficients of `Φ^*`**, `B⁻¹ * L`. -/
noncomputable def mehrstellenCoeffKernel : Zd 2 → ℝ :=
  kconv mehrstellenBInverse ninePhaseKernel

theorem summable_mehrstellenCoeffKernel : Summable mehrstellenCoeffKernel :=
  summable_kconv summable_mehrstellenBInverse summable_ninePhaseKernel

theorem gridFourier_mehrstellenCoeffKernel (θ : Fin 2 → ℝ) :
    gridFourier mehrstellenCoeffKernel θ = (mehrstellenPhase θ : ℂ) := by
  rw [mehrstellenCoeffKernel, gridFourier_kconv summable_mehrstellenBInverse
    summable_ninePhaseKernel, gridFourier_mehrstellenBInverse, gridFourier_ninePhaseKernel,
    ← Complex.ofReal_mul]
  congr 1
  have hb : 0 < 2 / 3 + (Real.cos (θ 0) + Real.cos (θ 1)) / 6 := by
    linarith [Real.neg_one_le_cos (θ 0), Real.neg_one_le_cos (θ 1)]
  have e : 1 - (gcos (θ 0) + gcos (θ 1)) / 12 = 2 / 3 + (Real.cos (θ 0) + Real.cos (θ 1)) / 6 := by
    unfold gcos; ring
  rw [mehrstellenPhase, e]
  field_simp

/-- The Fourier series of `Φ^*` with the coefficients `B⁻¹ * L` converges to it. -/
theorem hasSum_mehrstellenCoeffKernel (θ : Fin 2 → ℝ) :
    HasSum (fun n : Zd 2 => (mehrstellenCoeffKernel n : ℂ) *
      Complex.exp (((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) (mehrstellenPhase θ : ℂ) := by
  rw [← gridFourier_mehrstellenCoeffKernel]
  have hs : Summable (fun n : Zd 2 => (mehrstellenCoeffKernel n : ℂ) *
      Complex.exp (((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) := by
    refine Summable.of_norm_bounded summable_mehrstellenCoeffKernel.norm fun n => le_of_eq ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real]
  exact hs.hasSum

/-- **The Fourier coefficients of `Φ^*` are the kernel `B⁻¹ * L`.** -/
theorem mehrstellenCoeff_eq (n : Zd 2) : mehrstellenCoeff n = (mehrstellenCoeffKernel n : ℂ) := by
  set S := Set.univ.pi (fun _ : Fin 2 => Set.Icc (-Real.pi) Real.pi) with hS
  set a := mehrstellenCoeffKernel with ha
  set F : Zd 2 → (Fin 2 → ℝ) → ℂ := fun m θ =>
    (a m : ℂ) * Complex.exp (((∑ i, (((m - n) i : ℤ) : ℝ) * θ i : ℝ) : ℂ) * I) with hF
  have hint : ∀ θ : Fin 2 → ℝ, (mehrstellenPhase θ : ℂ) *
      Complex.exp (-(((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * I)) = ∑' m, F m θ := by
    intro θ
    rw [← (hasSum_mehrstellenCoeffKernel θ).tsum_eq, ← tsum_mul_right]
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
    exact summable_mehrstellenCoeffKernel.norm.const_smul _
  have hFm : ∀ m, ∫ θ in S, F m θ = (a m : ℂ) * (if m - n = 0 then ((4 * Real.pi ^ 2 : ℝ) : ℂ)
      else 0) := by
    intro m
    simp only [hF]
    rw [integral_const_mul, integral_square_exp]
  unfold mehrstellenCoeff
  rw [← hS]
  simp_rw [hint]
  rw [← integral_tsum_of_summable_integral_norm hFint hsum]
  simp_rw [hFm]
  rw [tsum_eq_single n (fun m hm => by simp [sub_eq_zero, hm])]
  simp only [sub_self, ite_true]
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp

/-! ## The coefficients as a series -/

/-- `L * f`, written out. -/
noncomputable def ninePhaseSum (f : Zd 2 → ℝ) (n : Zd 2) : ℝ :=
  10 / 3 * f n - 2 / 3 * (f (n - zbasis 0) + f (n + zbasis 0) + f (n - zbasis 1) +
    f (n + zbasis 1)) - 1 / 6 * (f (n - zbasis 0 - zbasis 1) + f (n - zbasis 0 + zbasis 1) +
      f (n + zbasis 0 - zbasis 1) + f (n + zbasis 0 + zbasis 1))

theorem kconv_ninePhaseKernel (f : Zd 2 → ℝ) (n : Zd 2) :
    kconv f ninePhaseKernel n = ninePhaseSum f n := by
  rw [kconv_comm]
  have H := ((((((((hasSum_delta_mul 0 n f (10 / 3)).add
    (hasSum_delta_mul (zbasis 0) n f (-(2 / 3)))).add
    (hasSum_delta_mul (-zbasis 0) n f (-(2 / 3)))).add
    (hasSum_delta_mul (zbasis 1) n f (-(2 / 3)))).add
    (hasSum_delta_mul (-zbasis 1) n f (-(2 / 3)))).add
    (hasSum_delta_mul (zbasis 0 + zbasis 1) n f (-(1 / 6)))).add
    (hasSum_delta_mul (zbasis 0 - zbasis 1) n f (-(1 / 6)))).add
    (hasSum_delta_mul (-zbasis 0 + zbasis 1) n f (-(1 / 6)))).add
    (hasSum_delta_mul (-zbasis 0 - zbasis 1) n f (-(1 / 6)))
  refine (hasSum_of_eq H (funext fun m => ?_) ?_).tsum_eq
  · simp only [ninePhaseKernel, axisInd_eq, diagInd_eq, sub_zero]; ring
  · have p1 : n - (zbasis 0 + zbasis 1) = n - zbasis 0 - zbasis 1 := by abel
    have p2 : n - (zbasis 0 - zbasis 1) = n - zbasis 0 + zbasis 1 := by abel
    have p3 : n - (-zbasis 0 + zbasis 1) = n + zbasis 0 - zbasis 1 := by abel
    have p4 : n - (-zbasis 0 - zbasis 1) = n + zbasis 0 + zbasis 1 := by abel
    rw [p1, p2, p3, p4, sub_zero, sub_neg_eq_add, sub_neg_eq_add, ninePhaseSum]
    ring

/-- `B⁻¹ * L = (3/2)∑ₖ S'^{*k} * L`, pointwise. -/
theorem mehrstellenCoeffKernel_eq_tsum (n : Zd 2) :
    HasSum (fun k => ninePhaseSum (kpow mehrstellenBStep k) n)
      (2 / 3 * mehrstellenCoeffKernel n) := by
  have hp : ∀ p, HasSum (fun k => kpow mehrstellenBStep k p)
      (∑' k, kpow mehrstellenBStep k p) := fun p =>
    (summable_neumann_at summable_mehrstellenBStep tsum_abs_mehrstellenBStep_lt p).hasSum
  have H := (((hp n).mul_left (10 / 3)).sub
    (((((hp (n - zbasis 0)).add (hp (n + zbasis 0))).add (hp (n - zbasis 1))).add
      (hp (n + zbasis 1))).mul_left (2 / 3))).sub
    (((((hp (n - zbasis 0 - zbasis 1)).add (hp (n - zbasis 0 + zbasis 1))).add
      (hp (n + zbasis 0 - zbasis 1))).add (hp (n + zbasis 0 + zbasis 1))).mul_left (1 / 6))
  refine hasSum_of_eq H (funext fun k => by simp only [ninePhaseSum]) ?_
  rw [mehrstellenCoeffKernel, kconv_ninePhaseKernel]
  simp only [ninePhaseSum, mehrstellenBInverse]
  ring

/-- `|L * f(n)| ≤ (20/3) sup|f|`, for `f = S'^{*k}`: at most `(20/3)2^{-k}`. -/
theorem abs_ninePhaseSum_kpow_le (k : ℕ) (n : Zd 2) :
    |ninePhaseSum (kpow mehrstellenBStep k) n| ≤ 20 / 3 * (1 / 2) ^ k := by
  have hM : ∀ p, |kpow mehrstellenBStep k p| ≤ (1 / 2) ^ k := fun p => by
    have h1 := (summable_kpow summable_mehrstellenBStep k).abs.le_tsum p
      (fun _ _ => abs_nonneg _)
    have h2 := tsum_abs_kpow_le summable_mehrstellenBStep k
    rw [hasSum_abs_mehrstellenBStep.tsum_eq] at h2
    exact h1.trans h2
  have hk : (0 : ℝ) ≤ (1 / 2) ^ k := by positivity
  unfold ninePhaseSum
  have a0 := abs_le.1 (hM n)
  have a1 := abs_le.1 (hM (n - zbasis 0)); have a2 := abs_le.1 (hM (n + zbasis 0))
  have a3 := abs_le.1 (hM (n - zbasis 1)); have a4 := abs_le.1 (hM (n + zbasis 1))
  have a5 := abs_le.1 (hM (n - zbasis 0 - zbasis 1))
  have a6 := abs_le.1 (hM (n - zbasis 0 + zbasis 1))
  have a7 := abs_le.1 (hM (n + zbasis 0 - zbasis 1))
  have a8 := abs_le.1 (hM (n + zbasis 0 + zbasis 1))
  rw [abs_le]
  constructor <;> linarith [a0.1, a0.2, a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1,
    a5.2, a6.1, a6.2, a7.1, a7.2, a8.1, a8.2]

/-- **The partial sum and the tail**: `|c_n - (3/2)∑_{k ≤ K} (S'^{*k} * L)(n)| ≤ 10·2^{-K}`. -/
theorem mehrstellenCoeffKernel_partial (K : ℕ) (n : Zd 2) :
    |mehrstellenCoeffKernel n -
        3 / 2 * ∑ k ∈ Finset.range (K + 1), ninePhaseSum (kpow mehrstellenBStep k) n| ≤
      10 * (1 / 2) ^ K := by
  have H := mehrstellenCoeffKernel_eq_tsum n
  have hsplit := H.summable.sum_add_tsum_nat_add (K + 1)
  rw [H.tsum_eq] at hsplit
  have hgeo : HasSum (fun k : ℕ => 20 / 3 * (1 / 2) ^ (K + 1) * (1 / 2 : ℝ) ^ k)
      (20 / 3 * (1 / 2) ^ (K + 1) * (1 - 1 / 2)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have htail := tsum_of_norm_bounded hgeo (f := fun k =>
    ninePhaseSum (kpow mehrstellenBStep (k + (K + 1))) n) fun k => by
      rw [Real.norm_eq_abs]
      calc _ ≤ 20 / 3 * (1 / 2) ^ (k + (K + 1)) := abs_ninePhaseSum_kpow_le _ n
        _ = _ := by ring
  rw [Real.norm_eq_abs] at htail
  have e : mehrstellenCoeffKernel n -
      3 / 2 * ∑ k ∈ Finset.range (K + 1), ninePhaseSum (kpow mehrstellenBStep k) n =
      3 / 2 * ∑' k, ninePhaseSum (kpow mehrstellenBStep (k + (K + 1))) n := by
    linear_combination (-3 / 2 : ℝ) * hsplit
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
  have : 3 / 2 * (20 / 3 * (1 / 2) ^ (K + 1) * (1 - 1 / 2 : ℝ)⁻¹) = 10 * (1 / 2) ^ K := by
    rw [pow_succ]; norm_num; ring
  nlinarith [abs_nonneg (∑' k, ninePhaseSum (kpow mehrstellenBStep (k + (K + 1))) n)]

/-! ## Walk counts -/

/-- `C(k, j)` for an integer `j`, zero outside `0 ≤ j ≤ k`, by factorials (so that the kernel
evaluates it quickly). -/
def binomZ (k : ℕ) (j : ℤ) : ℕ :=
  if 0 ≤ j ∧ j ≤ k then Nat.factorial k / (Nat.factorial j.toNat * Nat.factorial (k - j.toNat))
  else 0

theorem binomZ_eq_choose (k : ℕ) (j : ℤ) :
    binomZ k j = if 0 ≤ j then Nat.choose k j.toNat else 0 := by
  unfold binomZ
  by_cases h0 : 0 ≤ j
  · by_cases h1 : j ≤ k
    · rw [if_pos ⟨h0, h1⟩, if_pos h0, Nat.choose_eq_factorial_div_factorial (by omega)]
    · rw [if_neg (by tauto), if_pos h0, Nat.choose_eq_zero_of_lt (by omega)]
  · rw [if_neg (by tauto), if_neg h0]

/-- Pascal's rule for `binomZ`. -/
theorem binomZ_succ (k : ℕ) (j : ℤ) : binomZ (k + 1) j = binomZ k (j - 1) + binomZ k j := by
  simp only [binomZ_eq_choose]
  by_cases h0 : 0 ≤ j
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    rcases m with _ | m
    · simp
    · have e1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by push_cast; ring
      rw [e1, if_pos (by positivity), if_pos (by positivity), if_pos (by positivity)]
      simp only [Int.toNat_natCast]
      exact Nat.choose_succ_succ k m
  · rw [if_neg h0, if_neg (by omega), if_neg h0]

/-- The number of walks of `k` steps `±1` from `0` to `u`. -/
def walkCount (k : ℕ) (u : ℤ) : ℕ :=
  if ((k : ℤ) + u) % 2 = 0 then binomZ k (((k : ℤ) + u) / 2) else 0

theorem walkCount_succ (k : ℕ) (u : ℤ) :
    walkCount (k + 1) u = walkCount k (u - 1) + walkCount k (u + 1) := by
  unfold walkCount
  push_cast
  by_cases hpar : ((k : ℤ) + 1 + u) % 2 = 0
  · obtain ⟨p, hp⟩ : ∃ p : ℤ, (k : ℤ) + 1 + u = 2 * p := ⟨((k : ℤ) + 1 + u) / 2, by omega⟩
    rw [if_pos hpar, if_pos (by omega), if_pos (by omega)]
    have e1 : ((k : ℤ) + 1 + u) / 2 = p := by omega
    have e2 : ((k : ℤ) + (u - 1)) / 2 = p - 1 := by omega
    have e3 : ((k : ℤ) + (u + 1)) / 2 = p := by omega
    rw [e1, e2, e3, binomZ_succ]
  · rw [if_neg hpar, if_neg (by omega), if_neg (by omega)]

theorem walkCount_zero (u : ℤ) : walkCount 0 u = if u = 0 then 1 else 0 := by
  unfold walkCount
  simp only [binomZ_eq_choose, Nat.cast_zero, zero_add]
  by_cases hu : u = 0
  · subst hu; simp
  · rw [if_neg hu]
    by_cases hpar : u % 2 = 0
    · rw [if_pos hpar]
      split_ifs with h2
      · rw [Nat.choose_eq_zero_of_lt (by omega)]
      · rfl
    · rw [if_neg hpar]

/-- **`S'^{*k}` counts walks**: `S'^{*k}(n) = (-1/8)^k W_k(n₁ + n₂) W_k(n₁ - n₂)`. -/
theorem kpow_mehrstellenBStep (k : ℕ) (n : Zd 2) :
    kpow mehrstellenBStep k n =
      (-1 / 8 : ℝ) ^ k * ((walkCount k (n 0 + n 1) * walkCount k (n 0 - n 1) : ℕ) : ℝ) := by
  induction k generalizing n with
  | zero =>
    simp only [kpow, pow_zero, one_mul, walkCount_zero]
    unfold deltaZ
    by_cases hn : n = 0
    · subst hn; simp
    · have : ¬ (n 0 + n 1 = 0 ∧ n 0 - n 1 = 0) := by
        intro h; apply hn; rw [zd2_eq_iff]; simp; omega
      rw [if_neg hn]
      by_cases h1 : n 0 + n 1 = 0
      · rw [if_neg (by tauto : ¬ n 0 - n 1 = 0)]; simp
      · rw [if_neg h1]; simp
  | succ k ih =>
    have hstep : kpow mehrstellenBStep (k + 1) n = -(1 / 8) *
        (kpow mehrstellenBStep k (n - zbasis 0) + kpow mehrstellenBStep k (n + zbasis 0) +
          kpow mehrstellenBStep k (n - zbasis 1) + kpow mehrstellenBStep k (n + zbasis 1)) := by
      rw [kpow, kconv_comm]
      have H := (((hasSum_delta_mul (zbasis 0) n (kpow mehrstellenBStep k) (-(1 / 8))).add
        (hasSum_delta_mul (-zbasis 0) n (kpow mehrstellenBStep k) (-(1 / 8)))).add
        (hasSum_delta_mul (zbasis 1) n (kpow mehrstellenBStep k) (-(1 / 8)))).add
        (hasSum_delta_mul (-zbasis 1) n (kpow mehrstellenBStep k) (-(1 / 8)))
      refine (hasSum_of_eq H (funext fun m => ?_) ?_).tsum_eq
      · simp only [mehrstellenBStep, axisInd_eq]; ring
      · rw [sub_neg_eq_add, sub_neg_eq_add]; ring
    rw [hstep, ih, ih, ih, ih, walkCount_succ, walkCount_succ]
    simp only [Pi.add_apply, Pi.sub_apply, zbasis00, zbasis01, zbasis10, zbasis11]
    have q1 : n 0 - 1 + (n 1 - 0) = n 0 + n 1 - 1 := by ring
    have q2 : n 0 - 1 - (n 1 - 0) = n 0 - n 1 - 1 := by ring
    have q3 : n 0 + 1 + (n 1 + 0) = n 0 + n 1 + 1 := by ring
    have q4 : n 0 + 1 - (n 1 + 0) = n 0 - n 1 + 1 := by ring
    have q5 : n 0 - 0 + (n 1 - 1) = n 0 + n 1 - 1 := by ring
    have q6 : n 0 - 0 - (n 1 - 1) = n 0 - n 1 + 1 := by ring
    have q7 : n 0 + 0 + (n 1 + 1) = n 0 + n 1 + 1 := by ring
    have q8 : n 0 + 0 - (n 1 + 1) = n 0 - n 1 - 1 := by ring
    rw [q1, q2, q3, q4, q5, q6, q7, q8]
    push_cast
    ring

/-! ## The partial sum in exact arithmetic -/

/-- `W_k(a + b)W_k(a - b)`, in `ℚ`. -/
def walkQ (k : ℕ) (a b : ℤ) : ℚ := ((walkCount k (a + b) * walkCount k (a - b) : ℕ) : ℚ)

/-- **The partial sum** `(3/2)∑_{k ≤ K} (S'^{*k} * L)(a, b)`, in exact rational arithmetic. -/
def coeffPartial (K : ℕ) (a b : ℤ) : ℚ :=
  3 / 2 * ∑ k ∈ Finset.range (K + 1), (-1 / 8 : ℚ) ^ k *
    (10 / 3 * walkQ k a b - 2 / 3 * (walkQ k (a - 1) b + walkQ k (a + 1) b + walkQ k a (b - 1) +
      walkQ k a (b + 1)) - 1 / 6 * (walkQ k (a - 1) (b - 1) + walkQ k (a - 1) (b + 1) +
        walkQ k (a + 1) (b - 1) + walkQ k (a + 1) (b + 1)))

theorem coeffPartial_eq (K : ℕ) (n : Zd 2) :
    3 / 2 * ∑ k ∈ Finset.range (K + 1), ninePhaseSum (kpow mehrstellenBStep k) n =
      ((coeffPartial K (n 0) (n 1) : ℚ) : ℝ) := by
  unfold coeffPartial
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [ninePhaseSum, kpow_mehrstellenBStep, walkQ, Pi.add_apply, Pi.sub_apply, zbasis00,
    zbasis01, zbasis10, zbasis11, sub_zero, add_zero]
  push_cast
  ring_nf

set_option maxRecDepth 100000 in
theorem coeffPartial_11 : (2220256 : ℚ) / 10 ^ 7 + 10 / 2 ^ 30 ≤ coeffPartial 30 1 1 ∧
    coeffPartial 30 1 1 + 10 / 2 ^ 30 ≤ 2220260 / 10 ^ 7 := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem coeffPartial_20 : (2481838 : ℚ) / 10 ^ 7 + 10 / 2 ^ 30 ≤ coeffPartial 30 2 0 ∧
    coeffPartial 30 2 0 + 10 / 2 ^ 30 ≤ 2481841 / 10 ^ 7 := by
  decide +kernel

/-! ## Clause (3) -/

/-- The enclosure of a coefficient from the exact partial sum at `K = 30`. -/
theorem mehrstellenCoeffKernel_mem {n : Zd 2} {lo hi : ℚ}
    (hlo : lo + 10 / 2 ^ 30 ≤ coeffPartial 30 (n 0) (n 1))
    (hhi : coeffPartial 30 (n 0) (n 1) + 10 / 2 ^ 30 ≤ hi) :
    (lo : ℝ) ≤ mehrstellenCoeffKernel n ∧ mehrstellenCoeffKernel n ≤ hi := by
  have hp := mehrstellenCoeffKernel_partial 30 n
  rw [coeffPartial_eq, abs_le] at hp
  have hlo' : ((lo + 10 / 2 ^ 30 : ℚ) : ℝ) ≤ ((coeffPartial 30 (n 0) (n 1) : ℚ) : ℝ) :=
    Rat.cast_le.2 hlo
  have hhi' : ((coeffPartial 30 (n 0) (n 1) + 10 / 2 ^ 30 : ℚ) : ℝ) ≤ ((hi : ℚ) : ℝ) :=
    Rat.cast_le.2 hhi
  push_cast at hlo' hhi'
  have e : (10 : ℝ) * (1 / 2) ^ 30 = 10 / 2 ^ 30 := by norm_num
  rw [e] at hp
  constructor <;> linarith [hp.1, hp.2]

/-- **`prop:full-mehrstellen`(3).** `Φ^*(θ) = h²D^*(θ/h)` for every `h > 0`; its Fourier series
`∑ c_n e^{i⟨n,θ⟩}` converges to it; and `c_{(1,1)} ∈ [0.2220256, 0.2220260]`,
`c_{(2,0)} ∈ [0.2481838, 0.2481841]`, both real. -/
theorem full_mehrstellen_3 :
    (∀ h : ℝ, 0 < h → ∀ θ : Fin 2 → ℝ,
        mehrstellenPhase θ = h ^ 2 * mehrstellenSymbol h (h⁻¹ • θ)) ∧
      (∀ θ : Fin 2 → ℝ, HasSum (fun n : Zd 2 => mehrstellenCoeff n *
          Complex.exp (((∑ i, (n i : ℝ) * θ i : ℝ) : ℂ) * Complex.I)) (mehrstellenPhase θ : ℂ)) ∧
      (∃ x : ℝ, mehrstellenCoeff ![1, 1] = x ∧
        (2220256 : ℝ) / 10 ^ 7 ≤ x ∧ x ≤ (2220260 : ℝ) / 10 ^ 7) ∧
      ∃ x : ℝ, mehrstellenCoeff ![2, 0] = x ∧
        (2481838 : ℝ) / 10 ^ 7 ≤ x ∧ x ≤ (2481841 : ℝ) / 10 ^ 7 := by
  refine ⟨fun h hh θ => ?_, fun θ => ?_, ⟨_, mehrstellenCoeff_eq _, ?_⟩,
    ⟨_, mehrstellenCoeff_eq _, ?_⟩⟩
  · -- `Φ^*` is a function of the phase
    have hh2 : h ^ 2 ≠ 0 := by positivity
    have hc : ∀ i, h * (h⁻¹ • θ) i = θ i := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    have h9 : h ^ 2 * ninePointSymbol h (h⁻¹ • θ) = ninePointPhase θ := by
      simp only [ninePointSymbol, hc, ninePointPhase]
      field_simp
    have h5 : h ^ 2 / 12 * fivePointSymbol h (h⁻¹ • θ) = (gcos (θ 0) + gcos (θ 1)) / 12 := by
      have := fivePointSymbol_mul_sq hh (h⁻¹ • θ)
      rw [hc, hc] at this
      rw [← this]; ring
    rw [mehrstellenSymbol, h5, mehrstellenPhase, ← h9, mul_div_assoc]
  · simp_rw [mehrstellenCoeff_eq]
    exact hasSum_mehrstellenCoeffKernel θ
  · have := mehrstellenCoeffKernel_mem (n := ![1, 1]) coeffPartial_11.1 coeffPartial_11.2
    push_cast at this
    exact this
  · have := mehrstellenCoeffKernel_mem (n := ![2, 0]) coeffPartial_20.1 coeffPartial_20.2
    push_cast at this
    exact this

end ClauseThree

end Pyramids
