/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.RotationImage
import AffineHemigroup.FrameFamilies
import AffineHemigroup.InvariantOrders
import AffineHemigroup.ScaleShape
import AffineHemigroup.StableOrder

/-!
# `prop:separable-frame`, clauses (2) and (3): the Gaussian, and no other isotropic orbit

Blueprint: `blueprint/src/parts/07-computation.tex`. Wave 2, group J, Q-0281.

Clause (2) is `prop:frame-families`(2) at `A = Q`, `s = σ`. Clause (3) runs through
`B := Σ^{-1/2}A`: `μ_Σ = A_*μ^⊗` makes `μ_I = B_*μ^⊗`, and `BᵀB = AᵀΣ⁻¹A` is the inverse of
`A⁻¹ΣA⁻ᵀ`, so one is diagonal exactly when the other is; `lem:rotation-invariant-image` and its
converse do the rest. The frames: `A⁻¹ΣA⁻ᵀ = Λ` diagonal gives `C := AΛ^{1/2}` with `CCᵀ = Σ`, so
`Q := Σ^{-1/2}C` is orthogonal and `A = Σ^{1/2}QΛ^{-1/2}`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Matrix ProbabilityTheory Complex
open scoped Topology MatrixOrder RealInnerProductSpace ENNReal

variable {d : ℕ}

/-- The inverse of a diagonal matrix is diagonal. -/
theorem isDiag_inv {M : Mat d} (h : M.IsDiag) : M⁻¹.IsDiag := by
  rw [← h.diagonal_diag, inv_diagonal]
  exact isDiag_diagonal _

/-- `BᵀB (A⁻¹ΣA⁻ᵀ) = 1` for `B := m⁻¹A`, `m² = Σ`, `m` symmetric and invertible. -/
theorem frame_gram_mul {m A S : Mat d} (hmm : m * m = S) (hm1 : m⁻¹ * m = 1) (hmT : m⁻¹ᵀ = m⁻¹)
    (hA : A * A⁻¹ = 1) (hA' : A⁻¹ * A = 1) :
    (m⁻¹ * A)ᵀ * (m⁻¹ * A) * (A⁻¹ * S * A⁻¹ᵀ) = 1 := by
  subst hmm
  have h1 : ∀ X : Mat d, A * (A⁻¹ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
  have h2 : ∀ X : Mat d, m⁻¹ * (m * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hm1, Matrix.one_mul]
  rw [transpose_mul, hmT]
  simp only [Matrix.mul_assoc]
  rw [h1, h2, h2, ← transpose_mul, hA', transpose_one]

/-- For `Σ ∈ PD(d)` and `A ∈ GL(d)`, `B := Σ^{-1/2}A` has `BᵀB` diagonal exactly when
`A⁻¹ΣA⁻ᵀ` is. -/
theorem frame_gram_isDiag_iff {S : Mat d} (hS : S.PosDef) {A : Mat d} (hA : A ∈ glSet d) :
    (((msqrt S)⁻¹ * A)ᵀ * ((msqrt S)⁻¹ * A)).IsDiag ↔ (A⁻¹ * S * A⁻¹ᵀ).IsDiag := by
  have hAu : IsUnit A.det := hA
  have h := frame_gram_mul (msqrt_mul_self hS.posSemidef) (msqrt_inv_mul hS)
    (msqrt_inv_transpose S) (mul_nonsing_inv A hAu) (nonsing_inv_mul A hAu)
  have e1 := Matrix.inv_eq_right_inv h
  have e2 := Matrix.inv_eq_left_inv h
  constructor
  · intro hd
    rw [← e1]
    exact isDiag_inv hd
  · intro hd
    rw [← e2]
    exact isDiag_inv hd

/-- `Σ^{-1/2}A ∈ GL(d)`. -/
theorem msqrt_inv_mul_mem_glSet {S : Mat d} (hS : S.PosDef) {A : Mat d} (hA : A ∈ glSet d) :
    (msqrt S)⁻¹ * A ∈ glSet d := by
  have h1 : IsUnit (msqrt S)⁻¹.det := msqrt_inv_mem_glSet hS
  have h2 : IsUnit A.det := hA
  change IsUnit ((msqrt S)⁻¹ * A).det
  rw [det_mul]
  exact h1.mul h2

/-- **`prop:separable-frame`(2)**, the Gaussian: for `b > 0` and `Σ = Q diag(σ²) Qᵀ` with
`Q ∈ O(d)` and every `σᵢ > 0`, the centred Gaussian of covariance `2bΣ` is the frame family with the
Gaussian factors of `prop:frame-families`(2) at `A = Q`, `s = σ`. -/
theorem separable_frame_gaussian {b : ℝ} (hb : 0 < b) {S Q : Mat d} (hQ : Q ∈ orthSet d)
    (σ : Fin d → ℝ) (hσ : ∀ i, 0 < σ i) (hS : S = Q * Matrix.diagonal (fun i => σ i ^ 2) * Qᵀ) :
    multivariateGaussian 0 ((2 * b) • S) =
      frameFamily (fun _ s s' => gaussianReal 0 (2 * b * (s' ^ 2 - s ^ 2)).toNNReal) Q 0 σ := by
  have h := (frame_family_gaussian b hb.le
    (fun (_ : Fin d) s s' => gaussianReal 0 (2 * b * (s' ^ 2 - s ^ 2)).toNNReal)
    (fun _ _ _ _ _ => rfl)).1 Q (orthSet_subset_glSet hQ) σ (fun i => (hσ i).le)
  rw [h, hS]

/-- **`prop:separable-frame`(3)**: for `d ≥ 2` and the affine orbit of an isotropic law as in
`prop:affine-orbits`, if some `μ_Σ`, `Σ ∈ PD(d)`, is the image under some `A ∈ GL(d)` of a product
of probability measures on `ℝ`, then `μ_I` is the centred Gaussian of covariance `2bI` for some
`b ≥ 0`, and if `b > 0`, `A⁻¹ΣA⁻ᵀ` is diagonal. -/
theorem separable_frame_no_frame (hd : 2 ≤ d) (g : ℝ → ℝ)
    (μI : Measure (Rd d))
    [IsProbabilityMeasure μI]
    (hμI : ∀ ω : Rd d, charFun μI ω = ((Real.exp (-g (‖ω‖ ^ 2)) : ℝ) : ℂ))
    {S : Mat d} (hS : S.PosDef) {A : Mat d} (hA : A ∈ glSet d) (ν : Fin d → Measure ℝ)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (hprod : affineOrbit μI S = push A (prodLaw ν)) :
    ∃ b : ℝ, 0 ≤ b ∧ μI = multivariateGaussian 0 ((2 * b) • (1 : Mat d)) ∧
      (0 < b → Matrix.IsDiag (A⁻¹ * S * (A⁻¹)ᵀ)) := by
  set B := (msqrt S)⁻¹ * A with hB
  have hBgl : B ∈ glSet d := msqrt_inv_mul_mem_glSet hS hA
  have hμB : μI = push B (prodLaw ν) := by
    have h := congrArg (push (msqrt S)⁻¹) hprod
    rw [affineOrbit, push_push, push_push, msqrt_inv_mul hS, push_one] at h
    exact h
  have hrot : IsRotationInvariant (push B (prodLaw ν)) := by
    rw [← hμB]
    intro Q hQ
    haveI : IsProbabilityMeasure (push Q μI) := by
      rw [push]; exact Measure.isProbabilityMeasure_map (lin Q).continuous.aemeasurable
    refine eq_of_charFun_eq fun ω => ?_
    rw [push, charFun_map_lin, hμI, hμI, norm_lin_transpose_of_orth hQ]
  obtain ⟨b, hb, hG, -, hdiag⟩ := rotation_invariant_image hd ν hν B hBgl hrot
  refine ⟨b, hb, hμB.trans hG, fun hb0 => ?_⟩
  exact (frame_gram_isDiag_iff hS hA).1 (hdiag hb0)

/-- **`prop:separable-frame`(3)**, the frames: for `Σ ∈ PD(d)` and `A ∈ GL(d)`, `A⁻¹ΣA⁻ᵀ` is
diagonal if and only if `A = Σ^{1/2}QD` with `Q ∈ O(d)` and `D` diagonal. -/
theorem separable_frame_diag_iff {S : Mat d} (hS : S.PosDef) {A : Mat d} (hA : A ∈ glSet d) :
    Matrix.IsDiag (A⁻¹ * S * (A⁻¹)ᵀ) ↔
      ∃ Q ∈ orthSet d, ∃ D : Mat d, Matrix.IsDiag D ∧ A = msqrt S * Q * D := by
  have hAu : IsUnit A.det := hA
  constructor
  · intro hΛ
    set Λ := A⁻¹ * S * (A⁻¹)ᵀ with hΛdef
    have hΛpd : Λ.PosDef := by
      have := (posDef_act_iff (A := A⁻¹) (by
        change IsUnit A⁻¹.det
        rw [det_nonsing_inv]; exact hAu.ringInverse) S).2 hS
      simpa [act] using this
    set w : Fin d → ℝ := fun i => Λ i i with hw
    have hwpos : ∀ i, 0 < w i := fun i => hΛpd.diag_pos
    have hΛw : Λ = diagonal w := hΛ.diagonal_diag.symm
    set C := A * diagonal (fun i => Real.sqrt (w i)) with hC
    have hCC : C * Cᵀ = S := by
      rw [hC, transpose_mul, diagonal_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      have e : (fun i => Real.sqrt (w i) * Real.sqrt (w i)) = w := by
        funext i; exact Real.mul_self_sqrt (hwpos i).le
      rw [e, ← hΛw, hΛdef]
      simp only [Matrix.mul_assoc]
      rw [mul_nonsing_inv_cancel_left _ _ hAu, ← transpose_mul, mul_nonsing_inv A hAu,
        transpose_one, Matrix.mul_one]
    refine ⟨(msqrt S)⁻¹ * C, msqrt_inv_mul_mem_orthSet hS hCC,
      diagonal fun i => (Real.sqrt (w i))⁻¹, isDiag_diagonal _, ?_⟩
    rw [← Matrix.mul_assoc, msqrt_mul_inv hS, Matrix.one_mul, hC, Matrix.mul_assoc,
      diagonal_mul_diagonal]
    have e : (fun i => Real.sqrt (w i) * (Real.sqrt (w i))⁻¹) = fun _ => (1 : ℝ) := by
      funext i; exact mul_inv_cancel₀ (Real.sqrt_pos.2 (hwpos i)).ne'
    rw [e, diagonal_one, Matrix.mul_one]
  · rintro ⟨Q, hQ, D, hD, rfl⟩
    rw [← frame_gram_isDiag_iff hS hA]
    have hQQ : Qᵀ * Q = 1 := by
      have := (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 hQ
      simpa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
    have e : (msqrt S)⁻¹ * (msqrt S * Q * D) = Q * D := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (msqrt S)⁻¹, msqrt_inv_mul hS, Matrix.one_mul]
    rw [e, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQQ, Matrix.one_mul,
      ← hD.diagonal_diag, diagonal_transpose, diagonal_mul_diagonal]
    exact isDiag_diagonal _

/-- **`prop:separable-frame`(3)**, the converse: when `μ_I` is the centred Gaussian of covariance
`2bI`, `μ_Σ` is the image under every `A ∈ GL(d)` with `A⁻¹ΣA⁻ᵀ` diagonal of a product law. -/
theorem separable_frame_converse {b : ℝ} (hb : 0 ≤ b) {S : Mat d} (hS : S.PosDef)
    {A : Mat d} (hA : A ∈ glSet d) (hdiag : Matrix.IsDiag (A⁻¹ * S * (A⁻¹)ᵀ)) :
    ∃ ν : Fin d → Measure ℝ, (∀ i, IsProbabilityMeasure (ν i)) ∧
      affineOrbit (multivariateGaussian 0 ((2 * b) • (1 : Mat d))) S = push A (prodLaw ν) := by
  obtain ⟨ν, hν, hpush⟩ := rotation_invariant_image_converse ((msqrt S)⁻¹ * A)
    (msqrt_inv_mul_mem_glSet hS hA) ((frame_gram_isDiag_iff hS hA).2 hdiag) b hb
  refine ⟨ν, hν, ?_⟩
  rw [affineOrbit, ← hpush, push_push, ← Matrix.mul_assoc, msqrt_mul_inv hS, Matrix.one_mul]

end Pyramids
