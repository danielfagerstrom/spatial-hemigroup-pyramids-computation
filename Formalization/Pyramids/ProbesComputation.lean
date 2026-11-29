/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SubsamplingGrid
import Pyramids.SubsamplingNine
import Pyramids.Computation.NoCascade
import Pyramids.SeparableFrame
import Pyramids.Computation.TransferClose
import Pyramids.Computation.RingCascade
import Pyramids.MaternRiesz
import Pyramids.Jet.HessianLevelDifference
import Pyramids.Jet.GridJetFourier

/-!
# Positive probes: the computation module (blueprint chapters 6–8)

The boundary harness's second check (article-kit `docs/LINKAGE.md` rule 5, `linkage boundary`;
`linkage.toml` `[boundary]`), for the headline declarations of the computation paper (`adr/0007`):
the subsample of the discrete Helmholtz family, the missing first-order factorization, the frame
pyramid, the decimated solve, the ring, and the jet. Each probe **uses** one headline declaration
and keeps one clause of it, at concrete constants where that is cheap. A headline statement
weakened into something that still type-checks stops one of these from building.

The theory paper's probes are in `Pyramids.ProbesTheory`, a root of the module `pyramids`; this
file is a root of the module `computation`. It imports neither that file nor `Pyramids.Witnesses`.
It is part of the library (CI builds it, and the guard against unproved declarations scans it);
nothing imports it.
-/

namespace Pyramids

open AffineHemigroup
open MeasureTheory Set Filter
open scoped Topology

variable {d : ℕ}

/-! ## Chapter 6: the subsample of the discrete Helmholtz family -/

/-- `prop:helmholtz-subsampling`(3) in the plane, at `h = t = 1`, `q = 2`, `γ = 1`: the subsample
of the discrete Helmholtz kernel is not a member on the coarser grid. -/
theorem probe_subsampling_not_exact : ¬ IsExactSubsample 2 1 2 1 1 :=
  subsampling_not_exact (d := 2) le_rfl one_pos le_rfl le_rfl one_pos

/-- `prop:helmholtz-subsampling`(5) at `h = t = 1`, `q = 2`, `γ = 1` (review round 2 of the
computation paper, 2026-11-28, S6): the subsample of the nine-point kernel is not a multiple of a
nine-point member on the coarser grid. -/
theorem probe_subsampling_nine_point_not_exact : ¬ IsExactSubsampleNine 1 2 1 1 :=
  subsampling_nine_point_not_exact one_pos le_rfl le_rfl one_pos

/-! ## § 6: computation in the plane -/

/-- `cor:no-first-order-cascade`(1) in the plane at `t = 1`: the Helmholtz symbol is irreducible. -/
theorem probe_no_first_order_cascade_1 : Irreducible (helmholtzSymbolPoly 2 1) :=
  no_first_order_cascade_1 le_rfl one_pos

/-- `cor:no-first-order-cascade`(2) in the plane at `t = 1`: no product of first-order factors is
divisible by the Helmholtz symbol. -/
theorem probe_no_first_order_cascade_2 (k : ℕ) (F : Fin k → MvPolynomial (Fin 2) ℂ)
    (hF : ∀ j, (F j).totalDegree ≤ 1) (hne : ∏ j, F j ≠ 0) :
    ¬ helmholtzSymbolPoly 2 1 ∣ ∏ j, F j :=
  no_first_order_cascade_2 le_rfl one_pos k F hF hne

/-- `prop:separable-frame`, the frame clause: an isotropic law whose affine orbit meets a product
law in `d ≥ 2` is Gaussian. A clause that lost the Gaussian conclusion stops this. -/
theorem probe_separable_frame_no_frame (hd : 2 ≤ d) (g : ℝ → ℝ) (μI : Measure (Rd d))
    [IsProbabilityMeasure μI]
    (hμI : ∀ ω : Rd d, charFun μI ω = ((Real.exp (-g (‖ω‖ ^ 2)) : ℝ) : ℂ))
    {S : Mat d} (hS : S.PosDef) {A : Mat d} (hA : A ∈ glSet d) (ν : Fin d → Measure ℝ)
    (hν : ∀ i, IsProbabilityMeasure (ν i)) (hprod : affineOrbit μI S = push A (prodLaw ν)) :
    ∃ b : ℝ, 0 ≤ b ∧ μI = ProbabilityTheory.multivariateGaussian 0 ((2 * b) • (1 : Mat d)) := by
  obtain ⟨b, hb, hG, -⟩ := separable_frame_no_frame hd g μI hμI hS hA ν hν hprod
  exact ⟨b, hb, hG⟩

/-- `prop:transfer-uniformly-close` at the first level: the decimated solve's transfer function is
within `C (h/t)²` of the sampled continuum's on the whole phase box, uniformly for fine grids. -/
theorem probe_transfer_uniformly_close (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) :
    ∃ C ρ₀ : ℝ, 0 < C ∧ 0 < ρ₀ ∧ ∀ h t : ℝ, 0 < h → 0 < t → h / t ≤ ρ₀ → ∀ Θ ∈ phaseBox,
      ‖gridFourier (computedLevel s h t q 1) Θ - (continuumTransfer h t q 1 Θ : ℂ)‖ ≤
        C * (h / t) ^ 2 := by
  obtain ⟨C, ρ₀, hC, hρ, hb⟩ := transfer_uniformly_close s hq
  refine ⟨C, ρ₀, hC, hρ, fun h t hh ht hρt Θ hΘ => (hb h t hh ht hρt 1 le_rfl Θ hΘ).trans ?_⟩
  exact mul_le_of_le_one_right (by positivity) (min_le_left _ _)

/-- `cor:ring-cascade-error` keeps the bound: the ring's product over a cascade and the continuum's
both converge, and differ by at most the stated power of `e τ |ω| / 2N`. -/
theorem probe_ring_cascade_error {q : ℕ} (hq : 2 ≤ q) {τ : ℝ} (hτ : 0 < τ) {N : ℕ} (hN : 2 ≤ N)
    (hNe : Even N) (ψ₀ : ℝ) {ω : Fin 2 → ℝ} (hω : ω ≠ 0)
    (hNω : Real.exp 1 * τ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) ≤ N) :
    ∃ P₁ P₂ : ℝ,
      HasProd (fun i : ℕ => Real.exp (-(Real.log q *
        (1 - besselJ 0 (τ * ((q : ℝ) ^ i)⁻¹ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2)))))) P₂ ∧
      |P₁ - P₂| ≤ 4 * Real.log q / (1 - ((q : ℝ) ^ N)⁻¹) *
        (Real.exp 1 * τ * Real.sqrt (ω 0 ^ 2 + ω 1 ^ 2) / (2 * N)) ^ N := by
  obtain ⟨P₁, P₂, -, h2, hb⟩ := ring_cascade_error hq hτ hN hNe ψ₀ hω hNω
  exact ⟨P₁, P₂, h2, hb⟩

/-! ## § 7: the jet -/

/-- `prop:matern-hessian`, the Riesz clause, keeps the Laplacian: the trace of the Hessian of a
Matérn level is `t⁻²` times its level difference. -/
theorem probe_matern_hessian_riesz {t : ℝ} (ht : 0 < t) (G : Rd d → ℝ) (hGi : Integrable G)
    (hGhat : ∀ ω : Rd d,
      fourierPlus (fun x => (G x : ℂ)) ω = (((1 + t ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (f : L2C d) (v : Fin d → L2C d) (hv : ∀ i, IsWeakPartial2 i i (gconvC G f) (v i)) :
    ∀ᵐ x ∂volume, ∑ i, (v i : Rd d → ℂ) x = ((t ^ 2)⁻¹ : ℂ) * (gconvC G f x - f x) := by
  obtain ⟨-, -, -, hlap⟩ := matern_hessian_riesz ht G hGi hGhat f
  exact hlap v hv

/-- `cor:hessian-from-level-difference` keeps the first derivatives: each is a convolution with a
kernel of mass at most `1/(ct)`. -/
theorem probe_hessian_from_level_difference (hd : 1 ≤ d) {c t : ℝ} (hc : 0 < c) (ht : 0 < t)
    (G : Rd d → ℝ) (hGi : Integrable G) (hG0 : ∀ x, 0 ≤ G x)
    (hGhat : ∀ ω : Rd d,
      fourierPlus (fun x => (G x : ℂ)) ω = (((1 + (c * t) ^ 2 * ‖ω‖ ^ 2)⁻¹ : ℝ) : ℂ))
    (u₀ : L2C d) (k : Fin d) :
    ∃ H : Rd d → ℝ, Integrable H ∧ ∫ x, |H x| ≤ 1 / (c * t) ∧
      IsWeakPartial k (gconvC G u₀) (gconvC H u₀) := by
  obtain ⟨-, -, hH, -⟩ := hessian_from_level_difference hd hc ht G hGi hG0 hGhat u₀
  obtain ⟨H, hHi, hHm, -, hHp⟩ := hH k
  exact ⟨H, hHi, hHm, hHp⟩

/-- `prop:grid-jet`(5) in the plane at `h = 1`: the square root of the axis second difference has a
kernel decaying like `2/(π |m|)`, so it is not local. -/
theorem probe_grid_jet_5_root :
    Tendsto (fun m : ℤ => |(m : ℝ)| *
        |(halfSampleKernel (d := 2) 1 0 (m • zbasis 0)).re|) cofinite
      (𝓝 (2 / (Real.pi * 1))) :=
  (grid_jet_5_root (d := 2) one_pos 0).2.2.2

end Pyramids
