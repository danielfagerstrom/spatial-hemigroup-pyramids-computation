/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Defs.Helmholtz
import Mathlib.Algebra.MvPolynomial.Degrees

/-!
# The vocabulary of chapter 6: computation in the plane

Blueprint: `blueprint/src/parts/07-computation.tex`. Definitions only: nothing in this file claims
anything, and every identity the chapter's nodes state about these objects is a skeleton statement
(`PyramidsSkeleton.Ch06Computation`).

## What is already defined, and is not repeated here

* The grid `ℤ^d` and its kernels (`Zd`, `IsProbKernel`, `kconv`, `kpow`, `deltaZ`, `zbasis`,
  `gridFourier`), the symbol `gridSymbol` and the five-point resolvent `κ_t`
  (`discreteHelmholtz`) (`Defs/PaperVI.lean`).
* `g(x) = 2 - 2 cos x` (`gcos`), the five-point and nine-point symbols `D_5`, `D_9`
  (`fivePointSymbol`, `ninePointSymbol`), the nine-point resolvent `κ^9_t`
  (`ninePointHelmholtz`) (`Defs/Helmholtz.lean`).
* The renormalized subsample in sense (ii) of `def:exact-senses` (`IsExactSubsampleIn`,
  `Defs/Price.lean`), whose form `(∑ₘ λ(qm))⁻¹ λ(qk)` the renormalized subsample below repeats.

## What is defined here

* `def:subsampling-setting`: the two stencils (`PlaneStencil`), the stencil's symbol `D`
  (`stencilSymbol`), `D̃(θ) := h²D(θ/h)` (`subsTildeD`), the square `Π` (`phaseBox`), `c_2`
  (`subsC2`), the stencil's kernel `κ_t` (`stencilKernel`), its transfer `m` (`subsTransfer`), the
  subsample and the renormalized subsample of a kernel (`subsample`, `renormSubsample`), `S` and
  `S_γ` (`subsS`, `subsSPow`), the coarse member `κ'_{t'}` (`coarseMember`), the total variation
  distance (`kernelTV`), the representatives of `(ℤ/q)²` and the alias points
  (`aliasReps`, `aliasPt`), `Y_0` and `𝐘_q` (`subsY0`, `subsYq`);
* `def:computed-pyramid-levels`: the computed level `A_n` (`computedLevel`), the continuum
  transfer `𝒞_n` (`continuumTransfer`), the continuum level-`n` kernel (`continuumLevelKernel`)
  and its renormalized samples `𝒮_n` (`sampledLevel`);
* the objects the statements introduce: the alias sums `a`, `a_γ` (`aliasSum`), the floor `ξ_q`
  (`subsFloor`), the Fourier coefficients on `Π` (`torusCoeff`), the polynomial `1 + t²|ω|²`
  (`helmholtzSymbolPoly`), the Bessel function `J_n` (`besselJ`), the ring's exponent `P_N`
  (`ringExponent`) and its error `E_N` (`ringError`).

## Readings fixed here

* **Phases.** A phase `θ ∈ ℝ²` is a function `Fin 2 → ℝ`, as the phase of `gridFourier` is, and
  `|θ|² = θ₁² + θ₂²` is written out (the sup norm of `Fin 2 → ℝ` is never used). `Π = [-π, π]²` is
  `phaseBox`.
* **`D̃` at the letter**: `D̃(θ) := h²D(θ/h)` with `D` the stencil's symbol on `hℤ²`, a function of
  `ω ∈ ℝ²` (`fivePointSymbol`, `ninePointSymbol`). For `h > 0` it does not depend on `h`; the
  objects built on it (`c_2`, `Y_0`, `𝐘_q`, `ξ_q`) carry `h` as a parameter, and every statement
  reads them at an `h > 0`.
* **The transfer `m` is the formula** `ρ²/(ρ² + D̃(θ))`, `ρ = h/t`, a real function. The node
  writes `m := κ̂_t = ρ²/(ρ² + D̃)`; that the transform of `κ_t` is this formula is
  `prop:discrete-helmholtz` (five-point) and `prop:nine-point-family` (nine-point), so no claim is
  made here.
* **`𝐘_q` is an extended real**, `⨆_{Θ ∈ Π} ∑_{r ≠ 0} 1/D̃((Θ + 2πr)/q)` in `[0, ∞]`, so that its
  finiteness (`lem:subsampling-symbol-bounds`(1)) is a statement and not a junk value of a real
  supremum. For `Θ ∈ Π` and `r ≠ 0` in `{0, …, q-1}²` the point `(Θ + 2πr)/q` is not in `2πℤ²`, so
  `D̃` does not vanish there and no `1/0` enters. `c_2` is a real infimum of a set bounded below by
  `0`. `Y_0` is a finite real sum.
* **Kernels on the coarse grid are indexed by `ℤ²`**, as everywhere in the grid chapters: the
  subsample is `k ↦ K(qk)`, and the coarse member of range `t'` is the stencil's kernel at mesh
  `qh`, `stencilKernel s (q h) t'`.
* **The continuum level-`n` kernel** is defined by Fourier inversion of its transform, in the
  blueprint's convention `f̂(ω) = ∫ e^{i⟨ω,x⟩} f(x) dx`:
  `K_n(x) = (2π)⁻² ∫ ∏_{i<n}(1 + t²q^{2i}|ω|²)⁻¹ cos⟨ω, x⟩ dω`, the real form of
  `(2π)⁻² ∫ e^{-i⟨ω,x⟩} K̂_n(ω) dω` (the transform is even). It is integrable for `n ≥ 2`, the only
  levels the node samples; at `n ≤ 1` the definition is not read.
* **`J_n` for a natural order** is its power series
  `J_n(z) = ∑_{k ≥ 0} (-1)^k (z/2)^{2k+n}/(k!(n+k)!)`, which converges absolutely for every real
  `z`, so the `tsum` is never a junk value.
-/

namespace Pyramids

open MeasureTheory Set
open scoped ENNReal

/-! ## The setting of the subsampling statements (`def:subsampling-setting`) -/

/-- **The two stencils** of `def:subsampling-setting`: the five-point stencil of
`prop:discrete-helmholtz` at `d = 2` and the nine-point stencil of `prop:nine-point-family`. -/
inductive PlaneStencil
  | five
  | nine
  deriving DecidableEq

/-- **The stencil's symbol `D`** on `hℤ²`, a function of `ω ∈ ℝ²`: `D_5` or `D_9`. -/
noncomputable def stencilSymbol : PlaneStencil → ℝ → (Fin 2 → ℝ) → ℝ
  | .five => fivePointSymbol
  | .nine => ninePointSymbol

/-- **`D̃(θ) := h²D(θ/h)`** (`def:subsampling-setting`). -/
noncomputable def subsTildeD (s : PlaneStencil) (h : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  h ^ 2 * stencilSymbol s h (h⁻¹ • θ)

/-- **`Π := [-π, π]²`**. -/
def phaseBox : Set (Fin 2 → ℝ) := Set.univ.pi fun _ => Set.Icc (-Real.pi) Real.pi

/-- **`c_2 := inf_{θ ∈ Π, θ ≠ 0} D̃(θ)/|θ|²`** (`def:subsampling-setting`). -/
noncomputable def subsC2 (s : PlaneStencil) (h : ℝ) : ℝ :=
  sInf ((fun θ : Fin 2 → ℝ => subsTildeD s h θ / (θ 0 ^ 2 + θ 1 ^ 2)) '' (phaseBox \ {0}))

/-- **The stencil's kernel `κ_t` of range `t` on `hℤ²`** (`def:subsampling-setting`): the
five-point kernel of `prop:discrete-helmholtz` or the nine-point kernel `κ^9_t` of
`prop:nine-point-family`. -/
noncomputable def stencilKernel : PlaneStencil → ℝ → ℝ → Zd 2 → ℝ
  | .five, h, t => discreteHelmholtz 2 h t
  | .nine, h, t => ninePointHelmholtz h t

/-- **The transfer `m(θ) := ρ²/(ρ² + D̃(θ))`**, `ρ := h/t` (`def:subsampling-setting`). -/
noncomputable def subsTransfer (s : PlaneStencil) (h t : ℝ) (θ : Fin 2 → ℝ) : ℝ :=
  (h / t) ^ 2 / ((h / t) ^ 2 + subsTildeD s h θ)

/-- **The subsample** `k ↦ K(qk)` of a kernel `K` on `ℤ²`, read on the coarse grid
(`def:subsampling-setting`(1)). -/
def subsample (q : ℕ) (K : Zd 2 → ℝ) (k : Zd 2) : ℝ := K ((q : ℤ) • k)

/-- **The renormalized subsample**, the subsample divided by its mass `∑ₖ K(qk)`
(`def:subsampling-setting`(1)). -/
noncomputable def renormSubsample (q : ℕ) (K : Zd 2 → ℝ) (k : Zd 2) : ℝ :=
  (∑' j : Zd 2, K ((q : ℤ) • j))⁻¹ * K ((q : ℤ) • k)

/-- **`S`**, the renormalized subsample of `κ_t` (`def:subsampling-setting`(1)). -/
noncomputable def subsS (s : PlaneStencil) (h t : ℝ) (q : ℕ) : Zd 2 → ℝ :=
  renormSubsample q (stencilKernel s h t)

/-- **`S_γ`**, the renormalized subsample of `κ_t^{*γ}` (`def:subsampling-setting`(1)). -/
noncomputable def subsSPow (s : PlaneStencil) (h t : ℝ) (q γ : ℕ) : Zd 2 → ℝ :=
  renormSubsample q (kpow (stencilKernel s h t) γ)

/-- **The coarse member `κ'_{t'}` of range `t'`** (`def:subsampling-setting`(2)): the kernel of the
same stencil on `qhℤ²`, indexed by `ℤ²`. Its member of index `γ` is `kpow (coarseMember …) γ`. -/
noncomputable def coarseMember (s : PlaneStencil) (h : ℝ) (q : ℕ) (t' : ℝ) : Zd 2 → ℝ :=
  stencilKernel s (q * h) t'

/-- **`TV(K, K') := ½ ∑ₖ |K(k) - K'(k)|`** (`def:subsampling-setting`(3)). -/
noncomputable def kernelTV (K K' : Zd 2 → ℝ) : ℝ := (1 / 2) * ∑' k : Zd 2, |K k - K' k|

/-- **The representatives `{0, …, q-1}²` of `(ℤ/q)²`** (`def:subsampling-setting`(4)). -/
noncomputable def aliasReps (q : ℕ) : Finset (Zd 2) :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) q

/-- **The alias point `θ_r := (Θ + 2πr)/q`**. -/
noncomputable def aliasPt (q : ℕ) (Θ : Fin 2 → ℝ) (r : Zd 2) : Fin 2 → ℝ :=
  fun i => (Θ i + 2 * Real.pi * r i) / q

/-- **`Y_0 := ∑_{r ≠ 0} 1/D̃(2πr/q)`** (`def:subsampling-setting`(4)). -/
noncomputable def subsY0 (s : PlaneStencil) (h : ℝ) (q : ℕ) : ℝ :=
  ∑ r ∈ (aliasReps q).erase 0, 1 / subsTildeD s h (aliasPt q 0 r)

/-- **`𝐘_q := sup_{Θ ∈ Π} ∑_{r ≠ 0} 1/D̃((Θ + 2πr)/q)`** (`def:subsampling-setting`(4)), in
`[0, ∞]`. -/
noncomputable def subsYq (s : PlaneStencil) (h : ℝ) (q : ℕ) : ℝ≥0∞ :=
  ⨆ Θ ∈ phaseBox, ∑ r ∈ (aliasReps q).erase 0, ENNReal.ofReal (1 / subsTildeD s h (aliasPt q Θ r))

/-! ## The objects of the subsampling statements -/

/-- **The alias sum `a_γ(Θ) := ∑_{r ≠ 0} m(θ_r)^γ`** (`lem:subsampling-alias`); `a = a_1`. -/
noncomputable def aliasSum (s : PlaneStencil) (h t : ℝ) (q γ : ℕ) (Θ : Fin 2 → ℝ) : ℝ :=
  ∑ r ∈ (aliasReps q).erase 0, subsTransfer s h t (aliasPt q Θ r) ^ γ

/-- **The floor `ξ_q`** (`prop:subsampling-discrepancy`(2)): `Y_0 - (q²-1)/24` for the five-point
and `Y_0 - (q²-1)/12` for the nine-point stencil. -/
noncomputable def subsFloor : PlaneStencil → ℝ → ℕ → ℝ
  | .five, h, q => subsY0 .five h q - ((q : ℝ) ^ 2 - 1) / 24
  | .nine, h, q => subsY0 .nine h q - ((q : ℝ) ^ 2 - 1) / 12

/-- **The Fourier coefficient on `Π`**, `c_f(k) := (2π)⁻² ∫_Π f(Θ) e^{-i⟨k,Θ⟩} dΘ`
(`lem:dyadic-coefficient-bound`). -/
noncomputable def torusCoeff (f : (Fin 2 → ℝ) → ℂ) (k : Zd 2) : ℂ :=
  (((2 * Real.pi) ^ 2)⁻¹ : ℝ) *
    ∫ Θ in phaseBox, f Θ * Complex.exp (-(((∑ i, (k i : ℝ) * Θ i : ℝ) : ℂ) * Complex.I))

/-! ## The computed and the continuum levels (`def:computed-pyramid-levels`) -/

/-- **The computed level `A_n`** (`def:computed-pyramid-levels`): `A_0 := δ₀`, and `A_n` the
renormalized subsample of `κ_t * A_{n-1}`. -/
noncomputable def computedLevel (s : PlaneStencil) (h t : ℝ) (q : ℕ) : ℕ → Zd 2 → ℝ
  | 0 => deltaZ
  | n + 1 => renormSubsample q (kconv (stencilKernel s h t) (computedLevel s h t q n))

/-- **`𝒞_n(Θ) := ∏_{i<n} (1 + |Θ|²/(ρ_q² q^{2i}))⁻¹`**, `ρ_q := qh/t`, and `𝒞_0 = 1` (the empty
product) (`def:computed-pyramid-levels`). -/
noncomputable def continuumTransfer (h t : ℝ) (q n : ℕ) (Θ : Fin 2 → ℝ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 + (Θ 0 ^ 2 + Θ 1 ^ 2) / ((q * h / t) ^ 2 * (q : ℝ) ^ (2 * i)))⁻¹

/-- **The continuum level `n` of the Matérn pyramid of octave range `t`** in the plane, as a
kernel on `ℝ²` (`def:computed-pyramid-levels`): the inverse transform of
`∏_{i<n} (1 + t²q^{2i}|ω|²)⁻¹`, `(2π)⁻² ∫ ∏_{i<n}(1 + t²q^{2i}|ω|²)⁻¹ cos⟨ω, x⟩ dω`. -/
noncomputable def continuumLevelKernel (t : ℝ) (q n : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  ((2 * Real.pi) ^ 2)⁻¹ *
    ∫ ω : Fin 2 → ℝ, (∏ i ∈ Finset.range n,
      (1 + t ^ 2 * (q : ℝ) ^ (2 * i) * (ω 0 ^ 2 + ω 1 ^ 2))⁻¹) * Real.cos (ω 0 * x 0 + ω 1 * x 1)

/-- **`𝒮_n`**, the continuum level-`n` kernel sampled on `q^n hℤ²` and renormalized to mass one,
a kernel on `ℤ²` (`def:computed-pyramid-levels`, read for `n ≥ 2`). -/
noncomputable def sampledLevel (h t : ℝ) (q n : ℕ) (k : Zd 2) : ℝ :=
  (∑' j : Zd 2, continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * j i)⁻¹ *
    continuumLevelKernel t q n fun i => (q : ℝ) ^ n * h * k i

/-! ## The Helmholtz symbol as a polynomial (`cor:no-first-order-cascade`) -/

/-- **The polynomial `1 + t²|ω|² = 1 + t² ∑ᵢ ωᵢ²`** in `ℂ[ω_1, …, ω_d]`. -/
noncomputable def helmholtzSymbolPoly (d : ℕ) (t : ℝ) : MvPolynomial (Fin d) ℂ :=
  1 + MvPolynomial.C ((t : ℂ) ^ 2) * ∑ i, MvPolynomial.X i ^ 2

/-! ## The ring (`prop:ring-quadrature`, `cor:ring-cascade-error`) -/

/-- **The Bessel function of the first kind of natural order `n`**,
`J_n(z) := ∑_{k ≥ 0} (-1)^k (z/2)^{2k+n}/(k!(n+k)!)`. -/
noncomputable def besselJ (n : ℕ) (z : ℝ) : ℝ :=
  ∑' k : ℕ, (-1) ^ k * (z / 2) ^ (2 * k + n) / ((k.factorial : ℝ) * (n + k).factorial)

/-- **The ring's exponent** `P_N(z, φ_0) := 1 - N⁻¹ ∑_{j<N} cos(z cos(φ_0 + 2πj/N))`
(`prop:ring-quadrature`). -/
noncomputable def ringExponent (N : ℕ) (z φ₀ : ℝ) : ℝ :=
  1 - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, Real.cos (z * Real.cos (φ₀ + 2 * Real.pi * j / N))

/-- **The ring's error** `E_N(z, φ_0) := P_N(z, φ_0) - (1 - J_0(z))` (`prop:ring-quadrature`). -/
noncomputable def ringError (N : ℕ) (z φ₀ : ℝ) : ℝ := ringExponent N z φ₀ - (1 - besselJ 0 z)

end Pyramids
