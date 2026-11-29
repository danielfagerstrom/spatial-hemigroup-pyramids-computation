/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SeparableMatern
import AffineHemigroup.MaternNegativeMass
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
# `lem:affine-jet`(1): the tensor law

Blueprint: `blueprint/src/parts/08-jet.tex`. Wave 2, group J, Q-0281.

`(A_*μ) * D_Af = D_A(μ * f)` is `prop:separable-frame`'s frame identity applied to `D_Af`, since
`D_A⁻¹D_Af = f`; it holds at every point. The jet: `D_Au = |det A|⁻¹ u ∘ A⁻¹` is the composite with
a linear map, so its derivative is `|det A|⁻¹ Du(A⁻¹x) A⁻¹`, read through the inner product as
`|det A|⁻¹ A⁻ᵀ∇u(A⁻¹x)`, and its second derivative is `|det A|⁻¹ D²u(A⁻¹x)[A⁻¹·, A⁻¹·]`, whose
matrix in the standard basis is `|det A|⁻¹ A⁻ᵀ∇²u(A⁻¹x)A⁻¹`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Matrix
open scoped Topology RealInnerProductSpace

variable {d : ℕ}

/-- `D_A⁻¹ D_A f = f`. -/
theorem dilFun_inv_dilFun {A : Mat d} (hA : A ∈ glSet d) (f : Rd d → ℝ) :
    dilFun A⁻¹ (dilFun A f) = f := by
  have hAu : IsUnit A.det := hA
  funext y
  simp only [dilFun]
  rw [Matrix.nonsing_inv_nonsing_inv A hAu, lin_inv_mul_apply hAu, det_nonsing_inv,
    Ring.inverse_eq_inv', abs_inv, inv_inv, ← mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.2 hAu.ne_zero), one_mul]

/-- **`lem:affine-jet`(1)**, the tensor law: for a probability measure `μ`, `f ∈ L¹(ℝ^d)`,
`u := μ * f` and `A ∈ GL(d)`, `(A_*μ) * D_Af = D_Au`; if `u` is of class `C²`, so is `D_Au`, with
`∇(D_Au)(x) = |det A|⁻¹A⁻ᵀ∇u(A⁻¹x)` and `∇²(D_Au)(x) = |det A|⁻¹A⁻ᵀ∇²u(A⁻¹x)A⁻¹`. -/
theorem affine_jet_tensor (μ : Measure (Rd d)) [IsProbabilityMeasure μ] (f : Rd d → ℝ)
    (A : Mat d) (hA : A ∈ glSet d) :
    (convd (push A μ) (dilFun A f) =ᵐ[volume] dilFun A (convd μ f)) ∧
      (ContDiff ℝ 2 (convd μ f) →
        ContDiff ℝ 2 (dilFun A (convd μ f)) ∧
          ∀ x : Rd d,
            gradient (dilFun A (convd μ f)) x =
                |A.det|⁻¹ • lin (A⁻¹)ᵀ (gradient (convd μ f) (lin A⁻¹ x)) ∧
              hessMat (dilFun A (convd μ f)) x =
                |A.det|⁻¹ • ((A⁻¹)ᵀ * hessMat (convd μ f) (lin A⁻¹ x) * A⁻¹)) := by
  refine ⟨Eventually.of_forall fun x => ?_, fun hu => ?_⟩
  · rw [convd_push_eq_dilFun hA, dilFun_inv_dilFun hA]
  set u := convd μ f with hudef
  set c : ℝ := |A.det|⁻¹ with hc
  set L : Rd d →L[ℝ] Rd d := lin A⁻¹ with hL
  have hform : dilFun A u = c • (u ∘ L) := by
    funext x; simp [dilFun, hc, hL, smul_eq_mul]
  have hcd : ContDiff ℝ 2 (u ∘ L) := hu.comp L.contDiff
  have hdiff : Differentiable ℝ u := hu.differentiable (by norm_num)
  refine ⟨by rw [hform]; exact hcd.const_smul c, fun x => ⟨?_, ?_⟩⟩
  · -- the gradient
    have hfd : HasFDerivAt (dilFun A u) (c • (fderiv ℝ u (L x)).comp L) x := by
      rw [hform]
      exact ((hdiff (L x)).hasFDerivAt.comp x L.hasFDerivAt).const_smul c
    rw [gradient, hfd.fderiv]
    refine ext_inner_right ℝ fun w => ?_
    rw [InnerProductSpace.toDual_symm_apply, real_inner_smul_left, inner_lin_left,
      transpose_transpose, gradient, InnerProductSpace.toDual_symm_apply]
    simp [smul_eq_mul, hL]
  · -- the Hessian
    ext i j
    have h2 : iteratedFDeriv ℝ 2 (dilFun A u) x = c • iteratedFDeriv ℝ 2 (u ∘ L) x := by
      rw [hform]
      exact iteratedFDeriv_const_smul_apply (hcd.contDiffAt)
    have hcomp := L.iteratedFDeriv_comp_right hu x (i := 2) le_rfl
    simp only [hessMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, h2,
      ContinuousMultilinearMap.smul_apply, hcomp,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_two_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [hL, bilin_lin_ebasis, Matrix.mul_apply]
    congr 1
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, iteratedFDeriv_two_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.of_apply]
    ring

/-- **`lem:affine-jet`(1)**, the orbit: for the affine orbit of a law `μ_I` and `Σ ∈ PD(d)`,
`μ_Σ * f = D_{Σ^{1/2}}[μ_I * D_{Σ^{1/2}}⁻¹f]`. Typed for every probability measure `μ_I`. -/
theorem affine_jet_orbit (μI : Measure (Rd d)) [IsProbabilityMeasure μI] (f : Rd d → ℝ)
    {S : Mat d} (hS : S.PosDef) :
    convd (affineOrbit μI S) f =ᵐ[volume]
      dilFun (msqrt S) (convd μI (dilFun (msqrt S)⁻¹ f)) :=
  Eventually.of_forall fun x => convd_push_eq_dilFun (msqrt_mem_glSet hS) μI f x

end Pyramids
