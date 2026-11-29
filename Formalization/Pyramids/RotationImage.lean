/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.RotationProduct
import AffineHemigroup.SimilarityGeneral
import AffineHemigroup.IsotropicClassification
import AffineHemigroup.ParameterSpace
import AffineHemigroup.SimilarityLine
import AffineHemigroup.SimilarityBounded

/-!
# `lem:rotation-invariant-image`: a rotation-invariant linear image of a product law

Blueprint: `blueprint/src/parts/07-computation.tex`. Wave 2, group J, Q-0281.

The transform of `μ = B_*(ν₁ ⊗ ⋯ ⊗ ν_d)` is `F(|ω|²) = ∏ᵢ φᵢ((Bᵀω)ᵢ)`, `F` the radial profile,
which at
`ω = B⁻ᵀζ` reads `F(⟨ζ, Mζ⟩) = ∏ᵢ φᵢ(ζᵢ)`, `M = B⁻¹B⁻ᵀ = (BᵀB)⁻¹`. If `M` is diagonal, rescaling the
factors by `M_{ii}^{-1/2}` gives a rotation-invariant product law with profile `F`, which is
`e^{-bu}` by `lem:rotation-invariant-product`. Otherwise `M_{ij} ≠ 0` for some `i ≠ j`, and the
identity at `ζ = xeᵢ ± yeⱼ` gives `F(p) = F(p')` whenever `|p - p'| ≤ k(p + p')`,
`k = |M_{ij}|/(M_{ii}M_{jj})^{1/2} ∈ (0,1)`, which makes `F` constant on `(0,∞)`, hence `1`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Matrix ProbabilityTheory Complex
open scoped Topology MatrixOrder RealInnerProductSpace ENNReal

variable {d : ℕ}

/-- **A function constant at nearby scales is constant**: if `F(p) = F(p')` whenever `p, p' > 0`
and `|p - p'| ≤ k(p + p')` with `0 < k`, then `F(u) = F(1)` for every `u > 0`. Mathlib types
only. -/
theorem const_of_scale_eq {F : ℝ → ℝ} {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1)
    (h : ∀ p p' : ℝ, 0 < p → 0 < p' → |p - p'| ≤ k * (p + p') → F p = F p') :
    ∀ u : ℝ, 0 < u → F u = F 1 := by
  set δ := Real.log ((1 + k) / (1 - k)) with hδ
  have hτ : 1 < (1 + k) / (1 - k) := by rw [one_lt_div (by linarith)]; linarith
  have hδ0 : 0 < δ := Real.log_pos hτ
  -- one step in `log`-scale
  have hstep : ∀ s s' : ℝ, |s - s'| ≤ δ → F (Real.exp s) = F (Real.exp s') := by
    intro s s' hss
    refine h _ _ (Real.exp_pos _) (Real.exp_pos _) ?_
    set lr := Real.exp (s' - s) with hlr
    have hl : Real.exp s' = lr * Real.exp s := by rw [hlr, ← Real.exp_add]; ring_nf
    have hl1 : (1 - k) / (1 + k) ≤ lr := by
      rw [hlr, show (1 - k) / (1 + k) = Real.exp (-δ) by
        rw [hδ, Real.exp_neg, Real.exp_log (by positivity), inv_div]]
      exact Real.exp_le_exp.2 (by have := abs_le.1 hss; linarith)
    have hl2 : lr ≤ (1 + k) / (1 - k) := by
      rw [hlr, show (1 + k) / (1 - k) = Real.exp δ by rw [hδ, Real.exp_log (by positivity)]]
      exact Real.exp_le_exp.2 (by have := abs_le.1 hss; linarith)
    rw [hl]
    have he := Real.exp_pos s
    have hl0 : 0 < lr := Real.exp_pos _
    rw [show Real.exp s - lr * Real.exp s = (1 - lr) * Real.exp s by ring,
      show Real.exp s + lr * Real.exp s = (1 + lr) * Real.exp s by ring, abs_mul,
      abs_of_pos he, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    rw [div_le_iff₀ (by linarith)] at hl1
    rw [le_div_iff₀ (by linarith)] at hl2
    rw [abs_le]
    constructor <;> nlinarith
  -- by induction, `F(e^s) = F(1)` for `|s| ≤ nδ`
  have hn : ∀ n : ℕ, ∀ s : ℝ, |s| ≤ n * δ → F (Real.exp s) = F 1 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simp only [Nat.cast_zero, zero_mul] at hs
      rw [abs_nonpos_iff.1 hs, Real.exp_zero]
    | succ n ih =>
      intro s hs
      push_cast at hs
      have hn1 : (0 : ℝ) < n + 1 := by positivity
      set s' := s * (n / (n + 1)) with hs'
      have h1 : |s - s'| ≤ δ := by
        rw [hs', show s - s * (n / (n + 1)) = s / (n + 1) by field_simp; ring, abs_div,
          abs_of_pos hn1, div_le_iff₀ hn1]
        linarith
      have h2 : |s'| ≤ n * δ := by
        rw [hs', abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ n / (n + 1))]
        calc |s| * (n / (n + 1)) ≤ ((n + 1) * δ) * (n / (n + 1)) := by gcongr
          _ = n * δ := by field_simp
      rw [hstep s s' h1, ih s' h2]
  intro u hu
  obtain ⟨n, hnn⟩ := exists_nat_ge (|Real.log u| / δ)
  rw [div_le_iff₀ hδ0] at hnn
  rw [← Real.exp_log hu]
  exact hn n _ hnn

/-- `⟨xeᵢ + yeⱼ, M(xeᵢ + yeⱼ)⟩ = Mᵢᵢx² + 2Mᵢⱼxy + Mⱼⱼy²` for symmetric `M`. -/
theorem quad_two {M : Mat d} (hM : M.IsHermitian) (i j : Fin d) (x y : ℝ) :
    quad M (x • ebasis i + y • ebasis j) = M i i * x ^ 2 + 2 * M i j * x * y + M j j * y ^ 2 := by
  rw [quad_add_vec hM, quad_smul_vec, quad_smul_vec, quad_ebasis, quad_ebasis, map_smul,
    inner_smul_left, inner_smul_right, inner_ebasis_lin]
  simp only [conj_trivial]
  ring

/-- **`lem:rotation-invariant-image`**: for `d ≥ 2`, probability measures `ν₁, …, ν_d` on `ℝ` and
`B ∈ GL(d)`, if `μ := B_*(ν₁ ⊗ ⋯ ⊗ ν_d)` is invariant under `O(d)`, it is the centred Gaussian law
with covariance `2bI` for some `b ≥ 0` (`δ₀` when `b = 0`), and if `b > 0`, `BᵀB` is diagonal. -/
theorem rotation_invariant_image (hd : 2 ≤ d) (ν : Fin d → Measure ℝ)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (B : Mat d) (hB : B ∈ glSet d)
    (hrot : IsRotationInvariant (push B (prodLaw ν))) :
    ∃ b : ℝ, 0 ≤ b ∧ push B (prodLaw ν) = multivariateGaussian 0 ((2 * b) • (1 : Mat d)) ∧
      (b = 0 → push B (prodLaw ν) = Measure.dirac 0) ∧ (0 < b → Matrix.IsDiag (Bᵀ * B)) := by
  haveI : NeZero d := ⟨by omega⟩
  haveI hP := isProbabilityMeasure_prodLaw ν hν
  set μ := push B (prodLaw ν) with hμ
  haveI : IsProbabilityMeasure μ := by
    rw [hμ, push]; exact Measure.isProbabilityMeasure_map (lin B).continuous.aemeasurable
  set F := rprof μ with hF
  set φ : Fin d → ℝ → ℂ := fun i t => charFun (ν i) t with hφ
  have hφ0 : ∀ i, φ i 0 = 1 := fun i => by haveI := hν i; simp [hφ, charFun_zero]
  have hψ : ∀ ω, charFun μ ω = (F (‖ω‖ ^ 2) : ℂ) := charFun_eq_rprof hrot
  have hBu : IsUnit B.det := hB
  set A := B⁻¹ with hA
  have hAB : A * B = 1 := nonsing_inv_mul B hBu
  set M := A * Aᵀ with hM
  have hBA : ∀ v : Rd d, lin Bᵀ (lin Aᵀ v) = v := by
    intro v
    rw [show lin Bᵀ (lin Aᵀ v) = lin (Bᵀ * Aᵀ) v by rw [lin_mul]; rfl, ← transpose_mul, hAB,
      transpose_one, lin_one]
    rfl
  have hMq : ∀ ζ : Rd d, quad M ζ = ‖lin Aᵀ ζ‖ ^ 2 := fun ζ => by
    rw [show M = act A 1 by rw [act, Matrix.mul_one], quad_act, quad_one]
  have hkey : ∀ ζ : Rd d, (F (quad M ζ) : ℂ) = ∏ i, φ i (ζ i) := by
    intro ζ
    rw [hMq, ← hψ, hμ, charFun_push B hB, charFun_prodLaw ν hν, hBA]
  have hMh : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hM, transpose_mul,
      transpose_transpose]
  have hMpos : ∀ v : Rd d, v ≠ 0 → 0 < quad M v := by
    intro v hv
    rw [hMq]
    have : lin Aᵀ v ≠ 0 := fun h0 => hv (by rw [← hBA v, h0, map_zero])
    positivity
  have hdiagpos : ∀ i, 0 < M i i := fun i => by
    rw [← quad_ebasis M i]
    exact hMpos _ (by
      intro h; have := congrFun (congrArg WithLp.ofLp h) i; simp [ebasis] at this)
  -- `φᵢ(x) = F(Mᵢᵢx²)`
  have hφF : ∀ i (x : ℝ), φ i x = (F (M i i * x ^ 2) : ℂ) := by
    intro i x
    have h := hkey (x • ebasis i)
    rw [prod_smul_ebasis φ hφ0, quad_smul_vec, quad_ebasis, mul_comm] at h
    exact h.symm
  -- the conclusion from a profile `e^{-bu}`
  have hfin : ∀ b : ℝ, 0 ≤ b → (∀ u, 0 ≤ u → F u = Real.exp (-(b * u))) →
      μ = multivariateGaussian 0 ((2 * b) • (1 : Mat d)) ∧ (b = 0 → μ = Measure.dirac 0) := by
    intro b hb hFb
    have hcf : ∀ ω, charFun μ ω = ((Real.exp (-(b * ‖ω‖ ^ 2)) : ℝ) : ℂ) := fun ω => by
      rw [hψ, hFb _ (by positivity)]
    refine ⟨Measure.ext_of_charFun (funext fun ω => ?_), fun hb0 => ?_⟩
    · rw [hcf, charFun_gaussian_smul_one hb]
    · refine Measure.ext_of_charFun (funext fun ω => ?_)
      rw [hcf, hb0, charFun_dirac]
      simp
  by_cases hdiag : M.IsDiag
  · -- `M` diagonal: rescale the factors and read `lem:rotation-invariant-product`
    set c : Fin d → ℝ := fun i => (Real.sqrt (M i i))⁻¹ with hc
    have hcm : ∀ i, M i i * c i ^ 2 = 1 := fun i => by
      rw [hc, inv_pow, Real.sq_sqrt (hdiagpos i).le, mul_inv_cancel₀ (hdiagpos i).ne']
    set ν' : Fin d → Measure ℝ := fun i => (ν i).map fun x => c i * x with hν'
    have hν'p : ∀ i, IsProbabilityMeasure (ν' i) := fun i => by
      haveI := hν i; exact Measure.isProbabilityMeasure_map (by fun_prop)
    have hquadM : ∀ ζ : Rd d, quad M ζ = ∑ i, M i i * ζ i ^ 2 := by
      intro ζ
      rw [quad_eq_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hj; rw [hdiag (Ne.symm hj)]; ring
      · simp
    have hcf' : ∀ η : Rd d, charFun (prodLaw ν') η = (F (‖η‖ ^ 2) : ℂ) := by
      intro η
      rw [charFun_prodLaw ν' hν'p]
      have h := hkey (WithLp.toLp 2 fun i => c i * η i)
      rw [hquadM] at h
      simp only at h
      have hs : ∑ i, M i i * (c i * η i) ^ 2 = ‖η‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_pow, ← mul_assoc, hcm, one_mul, Real.norm_eq_abs, sq_abs]
      rw [hs] at h
      rw [h]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hν', hφ]
      rw [charFun_map_mul]
    have hrot' : IsRotationInvariant (prodLaw ν') := by
      intro Q hQ
      haveI := isProbabilityMeasure_prodLaw ν' hν'p
      refine Measure.ext_of_charFun (funext fun η => ?_)
      rw [charFun_push Q (orthSet_subset_glSet hQ), hcf', hcf',
        norm_lin_transpose_of_orth hQ]
    obtain ⟨b, hb, hcfb⟩ := prodLaw_rot_charFun hd ν' hν'p hrot'
    have hFb : ∀ u, 0 ≤ u → F u = Real.exp (-(b * u)) := by
      intro u hu
      have h1 := hcfb (Real.sqrt u • ebasis (0 : Fin d))
      rw [hcf', norm_smul_ebasis_zero, sq_abs, Real.sq_sqrt hu] at h1
      exact_mod_cast h1
    obtain ⟨h1, h2⟩ := hfin b hb hFb
    refine ⟨b, hb, h1, h2, fun _ => ?_⟩
    -- `BᵀB = M⁻¹` is diagonal
    have hMinv : M⁻¹ = Bᵀ * B := by
      rw [hM, Matrix.mul_inv_rev, hA, transpose_nonsing_inv, nonsing_inv_nonsing_inv _ hBu,
        nonsing_inv_nonsing_inv _ (by rw [det_transpose]; exact hBu)]
    have hMd : M = diagonal (fun i => M i i) := hdiag.diagonal_diag.symm
    rw [← hMinv, hMd, inv_diagonal]
    exact isDiag_diagonal _
  · -- `M` not diagonal: `F` is `1`
    have hex : ∃ i j, i ≠ j ∧ M i j ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hdiag fun i j hij => hcon i j hij
    obtain ⟨i, j, hij, hm⟩ := hex
    set a := M i i
    set cc := M j j
    set m := M i j
    have ha := hdiagpos i
    have hc := hdiagpos j
    have hMji : M j i = m := by have := hMh.apply j i; simpa using this.symm
    -- `m² < a c`
    have hmin : m ^ 2 < a * cc := by
      have h := hMpos (cc • ebasis i + (-m) • ebasis j) (by
        intro h0
        have := congrFun (congrArg WithLp.ofLp h0) i
        simp only [ebasis, neg_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.single_eq_same,
          smul_eq_mul,
          mul_one, PiLp.neg_apply, ne_eq, hij, not_false_eq_true, PiLp.single_eq_of_ne, mul_zero,
          neg_zero, add_zero, PiLp.zero_apply] at this
        exact hc.ne' this)
      rw [quad_two hMh] at h
      nlinarith
    -- the reflection `y ↦ -y`
    have hrefl : ∀ x y : ℝ, F (a * x ^ 2 + 2 * m * x * y + cc * y ^ 2) =
        F (a * x ^ 2 - 2 * m * x * y + cc * y ^ 2) := by
      intro x y
      have h1 := hkey (x • ebasis i + y • ebasis j)
      have h2 := hkey (x • ebasis i + (-y) • ebasis j)
      rw [quad_two hMh, prod_two_ebasis φ hφ0 hij] at h1 h2
      rw [hφF j (-y), neg_sq, ← hφF j y, ← h1] at h2
      have := h2.symm
      exact_mod_cast (show (F (a * x ^ 2 + 2 * m * x * y + cc * y ^ 2) : ℂ) =
        (F (a * x ^ 2 - 2 * m * x * y + cc * y ^ 2) : ℂ) by
          rw [this]; congr 2; ring)
    set κ := m / Real.sqrt (a * cc) with hκ
    have hsac : 0 < Real.sqrt (a * cc) := Real.sqrt_pos.2 (by positivity)
    have hκ0 : κ ≠ 0 := div_ne_zero hm hsac.ne'
    have hκ1 : |κ| < 1 := by
      rw [hκ, abs_div, abs_of_pos hsac, div_lt_one hsac]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hmin
    have hstep : ∀ p p' : ℝ, 0 < p → 0 < p' → |p - p'| ≤ |κ| * (p + p') → F p = F p' := by
      intro p p' hp hp' hpp
      set S := (p + p') / 2
      set T := (p - p') / (2 * κ)
      have hT : |T| ≤ S := by
        rw [abs_div, abs_mul, abs_two, div_le_iff₀ (by positivity)]
        calc |p - p'| ≤ |κ| * (p + p') := hpp
          _ = (p + p') / 2 * (2 * |κ|) := by ring
      have hST1 : 0 ≤ S + T := by linarith [neg_abs_le T]
      have hST2 : 0 ≤ S - T := by linarith [le_abs_self T]
      set X := (Real.sqrt (S + T) + Real.sqrt (S - T)) / 2
      set Y := (Real.sqrt (S + T) - Real.sqrt (S - T)) / 2
      have hXY1 : X ^ 2 + Y ^ 2 = S := by
        have e1 := Real.sq_sqrt hST1
        have e2 := Real.sq_sqrt hST2
        simp only [X, Y]
        nlinarith
      have hXY2 : 2 * X * Y = T := by
        have e1 := Real.sq_sqrt hST1
        have e2 := Real.sq_sqrt hST2
        simp only [X, Y]
        nlinarith
      set x := X / Real.sqrt a
      set y := Y / Real.sqrt cc
      have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
      have hsc : 0 < Real.sqrt cc := Real.sqrt_pos.2 hc
      have hx : a * x ^ 2 = X ^ 2 := by
        simp only [x]; rw [div_pow, Real.sq_sqrt ha.le]; field_simp; exact mul_comm _ _
      have hy : cc * y ^ 2 = Y ^ 2 := by
        simp only [y]; rw [div_pow, Real.sq_sqrt hc.le]; field_simp; exact mul_comm _ _
      have hxy : 2 * m * x * y = κ * (2 * X * Y) := by
        simp only [x, y, hκ]
        rw [Real.sqrt_mul ha.le]
        field_simp
        exact mul_right_comm _ _ _
      have hp1 : a * x ^ 2 + 2 * m * x * y + cc * y ^ 2 = p := by
        rw [hx, hy, hxy, hXY2]
        simp only [T, S] at *
        field_simp
        linarith [hXY1]
      have hp2 : a * x ^ 2 - 2 * m * x * y + cc * y ^ 2 = p' := by
        rw [hx, hy, hxy, hXY2]
        simp only [T, S] at *
        field_simp
        linarith [hXY1]
      rw [← hp1, ← hp2]
      exact hrefl x y
    have hconst := const_of_scale_eq (abs_pos.2 hκ0) hκ1 hstep
    have hF1 : F 1 = 1 := by
      have hlim : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
        (continuous_rprof.tendsto 0).mono_left nhdsWithin_le_nhds
      have hev : F =ᶠ[𝓝[>] (0 : ℝ)] fun _ => F 1 := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        exact hconst u hu
      have h0 : F 0 = 1 := rprof_zero
      rw [h0] at hlim
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' hev.symm) hlim
    have hFb : ∀ u, 0 ≤ u → F u = Real.exp (-(0 * u)) := by
      intro u hu
      rw [zero_mul, neg_zero, Real.exp_zero]
      rcases hu.eq_or_lt with h | h
      · rw [← h]; exact rprof_zero
      · rw [hconst u h, hF1]
    obtain ⟨h1, h2⟩ := hfin 0 le_rfl hFb
    exact ⟨0, le_rfl, h1, h2, fun h => absurd h (lt_irrefl 0)⟩

/-- **`lem:rotation-invariant-image`**, the converse: if `BᵀB` is diagonal, every centred Gaussian
law with covariance `2bI`, `b ≥ 0`, is `B_*(ν₁ ⊗ ⋯ ⊗ ν_d)` for some probability measures `νᵢ`. -/
theorem rotation_invariant_image_converse (B : Mat d) (hB : B ∈ glSet d)
    (hdiag : Matrix.IsDiag (Bᵀ * B)) (b : ℝ) (hb : 0 ≤ b) :
    ∃ ν : Fin d → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) ∧
      push B (prodLaw ν) = multivariateGaussian 0 ((2 * b) • (1 : Mat d)) := by
  have hBu : IsUnit B.det := hB
  set G := Bᵀ * B with hG
  have hGpos : ∀ i, 0 < G i i := by
    intro i
    have h : G i i = ‖lin B (ebasis i)‖ ^ 2 := by
      rw [← quad_ebasis G i, hG, show Bᵀ * B = act Bᵀ 1 by rw [act, Matrix.mul_one,
        transpose_transpose], quad_act, quad_one, transpose_transpose]
    rw [h]
    have : lin B (ebasis i) ≠ 0 := by
      intro h0
      have h1 := lin_inv_mul_apply hBu (ebasis i)
      rw [h0, map_zero] at h1
      have := congrFun (congrArg WithLp.ofLp h1) i
      simp [ebasis] at this
    positivity
  set ν : Fin d → Measure ℝ := fun i => gaussianReal 0 (2 * b / G i i).toNNReal with hν
  have hνp : ∀ i, IsProbabilityMeasure (ν i) := fun i => by simp only [hν]; infer_instance
  refine ⟨ν, hνp, ?_⟩
  haveI := isProbabilityMeasure_prodLaw ν hνp
  refine Measure.ext_of_charFun (funext fun ω => ?_)
  rw [charFun_push B hB, charFun_prodLaw ν hνp, charFun_gaussian_smul_one hb]
  simp only [hν, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  push_cast
  congr 1
  -- `∑ᵢ (Bᵀω)ᵢ²/Gᵢᵢ = |ω|²`
  have hGinv : G⁻¹ = diagonal fun i => (G i i)⁻¹ := by
    have hGd : G = diagonal (fun i => G i i) := hdiag.diagonal_diag.symm
    have hu : IsUnit (fun i => G i i) := Pi.isUnit_iff.2 fun i => (hGpos i).ne'.isUnit
    rw [hGd, inv_diagonal]
    congr 1
    funext i
    simp [Ring.inverse, hu]
  have hq : quad G⁻¹ (lin Bᵀ ω) = ‖ω‖ ^ 2 := by
    have hGi : G⁻¹ = B⁻¹ * B⁻¹ᵀ := by
      rw [hG, Matrix.mul_inv_rev, transpose_nonsing_inv]
    rw [hGi, show B⁻¹ * B⁻¹ᵀ = act B⁻¹ 1 by rw [act, Matrix.mul_one], quad_act, quad_one,
      show lin B⁻¹ᵀ (lin Bᵀ ω) = lin (B⁻¹ᵀ * Bᵀ) ω by rw [lin_mul]; rfl, ← transpose_mul,
      mul_nonsing_inv B hBu, transpose_one, lin_one]
    rfl
  have hsum : ∑ i, (lin Bᵀ ω) i ^ 2 / G i i = ‖ω‖ ^ 2 := by
    rw [← hq, hGinv, quad_eq_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [diagonal_apply_eq]; ring
    · intro j _ hj; simp [diagonal_apply_ne _ (Ne.symm hj)]
    · simp
  have hr : ∑ x, ((2 * b / G x x).toNNReal : ℝ) * (lin Bᵀ ω x) ^ 2 / 2 = b * ‖ω‖ ^ 2 := by
    rw [← hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.coe_toNNReal _ (div_nonneg (by positivity) (hGpos i).le)]
    have := (hGpos i).ne'
    field_simp
  simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, neg_inj]
  exact_mod_cast hr

end Pyramids
