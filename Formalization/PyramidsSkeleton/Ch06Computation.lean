/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Computation.DyadicBound
import Pyramids.Computation.NoRegularRing
import Pyramids.Computation.RingCascade
import Pyramids.Computation.RingQuadrature
import Pyramids.Computation.SampledPoisson
import Pyramids.Computation.SubsamplingAlias
import Pyramids.Computation.SubsamplingLower
import Pyramids.Computation.SubsamplingSup
import Pyramids.Computation.TransferClose
import Pyramids.NoFactorization
import Pyramids.Defs.Computation
import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# The target types of chapter 6: computation in the plane

Blueprint: `blueprint/src/parts/07-computation.tex`. **This file carries `sorry`s and is not part
of the proved library `Pyramids`.** Every `\notready` statement node of the chapter is typed here,
one declaration per clause or group of clauses; the two definition nodes are
`Pyramids.Defs.Computation`'s. The four moved nodes (`prop:recursion-helmholtz`,
`lem:rotation-invariant-product`, `lem:rotation-invariant-image`, `prop:separable-frame`) are
machine-checked and untouched; `lem:no-first-order-factorization` (chapter 4) is the machine-checked
`no_first_order_factorization`, whose polynomial-as-function reading `cor:no-first-order-cascade`
lifts to `ℂ[ω_1, …, ω_d]`.

Moved to the proved library in wave 1b (`Pyramids/Computation/`): the three declarations of
`cor:no-first-order-cascade`, `subsampling_alias` (the general formula of `lem:subsampling-alias`),
`dyadic_coefficient_bound`, `no_regular_ring` and the three declarations of `prop:ring-quadrature`.
Their statements are unchanged; items 7, 10, 12 and 13 below describe them.
Moved in wave 1f: `subsampling_alias_renorm` (to `Computation/SubsamplingAlias.lean`, beside
`subsampling_alias`), the two declarations of `lem:subsampling-symbol-bounds`
(`Computation/SymbolBounds.lean`) and `ring_cascade_error` (`Computation/RingCascade.lean`), with
their statements unchanged; items 6 and 11 below describe them.
Moved in wave 3b: the four declarations of `prop:transfer-uniformly-close`,
`sampledLevel_summable_poisson` (to `Computation/SampledPoisson.lean`) and
`transfer_uniformly_close`, `_sample`, `_sampled_levels` (to `Computation/TransferClose.lean`), with
their statements unchanged; items 8 and 9 below describe them.
Moved in wave 3b (the queue machine): `subsampling_discrepancy_1` (to
`Computation/SubsamplingSup.lean`) and `subsampling_discrepancy_2` (to
`Computation/SubsamplingLower.lean`), with their statements unchanged; items 2 to 4 below describe
them. Clauses (3) and (4) of `prop:subsampling-discrepancy` remain here; the second conjunct of
`subsampling_discrepancy_4`, its lower bound, is proved as `subsampling_discrepancy_4_lower`
(`Computation/SubsamplingLower.lean`), and the bounds in total variation are open.

## What writing it down found

1. **Two stencils, one setting.** `def:subsampling-setting` lets `D` be `D_5` or `D_9`; the
   setting is a parameter `s : PlaneStencil`, and each statement "for either stencil" is
   quantified over it. Where a statement differs by stencil (`c_2`, `ξ_q`, the logarithm of
   `prop:subsampling-discrepancy`(3)), the two cases are separate conjuncts or a definition by
   cases (`subsFloor`).
2. **Sups and infs without junk.** `sup_{Θ ∈ Π} |F(Θ)| ≤ B` is `∀ Θ ∈ Π, ‖F(Θ)‖ ≤ B`. A lower bound
   on `inf_{t'} sup_Θ`, which no real `sSup`/`sInf` can carry without junk values, is
   `∀ t' > 0, ∃ Θ ∈ Π, c ≤ ‖…‖`: the two are equivalent up to an arbitrarily small loss in `c`,
   and the existential form is the stronger. Accordingly
   `liminf_{ρ → 0} ρ⁻² inf_{t'} sup_Θ |…| ≥ ξ` is
   `∀ ε > 0, ∀ᶠ ρ in 𝓝[>] 0, ∀ t' > 0, ∃ Θ ∈ Π, (ξ - ε)ρ² ≤ ‖…‖`, equivalent to it, and
   "`liminf … > 0`" is `∃ c > 0` with the same form. `𝐘_q` is an extended real
   (`Defs/Computation.lean`), and its finiteness a conjunct; clause (1) of
   `prop:subsampling-discrepancy` reads its `toReal`.
3. **`ρ → 0` at a fixed mesh.** Every object of the subsampling statements is a function of `ρ`
   and the phase only, but is written with `h` and `t`. A limit `ρ → 0` is taken along
   `𝓝[>] 0` at a fixed `h > 0` with `t = h/ρ`, for every `h > 0` (chapter 5's reading); a bound
   "for every `ρ`" or "for `ρ ≤ ρ_0`" is for every `h, t > 0` (with `h/t ≤ ρ_0`), its constant
   chosen before `h` and `t`.
4. **Uniformity in the member.** "A member of index `γ' ≥ 2`, of any range, is at sup distance at
   least `0.02` from `S` for all small `ρ`" is typed with the threshold on `ρ` chosen before
   `γ'` and `t'` (`∀ᶠ ρ, ∀ γ' ≥ 2, ∀ t' > 0`), which the proof gives and the next sentence needs.
   That next sentence, "no coarse member, of any index and any range, is closer to `S` than order
   `ρ²`", is typed as its own conjunct (`∃ c > 0, ∀ᶠ ρ, ∀ γ' ≥ 1, ∀ t' > 0, ∃ Θ`), although it
   follows from the two before; "the members of index 1 attain that order" is clause (1).
5. **Total variation without junk.** `TV` is a `tsum`; each `TV` bound states the summability of
   `|K - K'|` beside it, so that a junk `0` cannot make it vacuous. The renormalized subsamples
   divide by a mass `∑ₖ K(qk)` that is positive for the kernels read here; a junk mass would make
   the statements false at `Θ = 0`, not vacuous.
6. **The alias formula on a summable kernel** states the subsample summable, its transfer and its
   mass. The transfer of the renormalized subsamples is stated in the letter's form
   `(m(Θ/q)^γ + a_γ(Θ))/(1 + a_γ(0))`, for `γ = 1` (`S`) and every `γ ≥ 1` (`S_γ`); periodicity of
   the full sums is `F(Θ + 2πeᵢ) = F(Θ)` for `i = 1, 2`, for every `γ ≥ 1`; evenness of `a_γ`
   likewise. `m` is the formula (`Defs/Computation.lean`); that `κ̂_t` is that formula is
   `prop:discrete-helmholtz` and `prop:nine-point-family`.
7. **The dyadic lemma's hypotheses.** `f` is complex-valued (the functions it is applied to are
   real, a special case); "`f ∈ C³(ℝ²)`" is `ContDiff ℝ 3 f`; "supported in `K`" is
   `Function.support f ⊆ K`, with `|Θ|` the Euclidean norm written out; `|∂^α f| ≤ Aε^{-|α|}`
   for `|α| ≤ 3` is the bound on `iteratedFDeriv ℝ k f Θ` evaluated on every `k`-tuple of
   coordinate vectors, `k ≤ 3`, which is every mixed partial of order `k`. "`C_0` an absolute
   constant" is `∃ C₀` before every other quantifier. The conclusion states the summability of
   `|c_f|` beside the bound.
8. **The continuum level** is the inverse transform of its product (`continuumLevelKernel`), and
   `𝒮_n` its renormalized samples on `q^n hℤ²` (`sampledLevel`). The Poisson form of `𝒮̂_n`, a
   claim inside the definition node proved in its annotation, is typed with the summability and
   positivity of the samples as `sampledLevel_summable_poisson` (skeleton review 06-07, m1), tagged
   on `prop:transfer-uniformly-close`, whose proof reads it first; the proposition reads `𝒮̂_n` as
   the transform of the defined kernel.
9. **`O(ρ⁴)` uniformly in `n`** is `∃ C ρ₀ > 0, ∀ h t, h/t ≤ ρ₀ → ∀ n ≥ 2, ∀ Θ ∈ Π, ‖…‖ ≤ Cρ⁴`.
   The three sentences of `prop:transfer-uniformly-close` are three declarations, each with its
   own constants, each positive (skeleton review 06-07, m3: a uniform form; a proof may always
   enlarge a constant); the third follows from the first two.
10. **Bessel functions.** `J_n` for natural `n` is its power series (`besselJ`). In
   `prop:ring-quadrature`(1) the series over `n ≥ 1` is a `HasSum`, indexed from `0` by `n + 1`,
   and `(-1)^{nN/2}` is `(-1)^{n(N/2)}`, `N` being even. "`N → ∞` through the even integers" is
   `N = 2m`, `m → ∞`. "`sup_{φ₀} |E_N| = 2|J_N(z)|(1 + o(1))`" and "`2|J_N(z)| ∼ 2(z/2)^N/N!`" are
   `Asymptotics.IsEquivalent`; the sup over `φ₀` is a real `iSup` of a bounded family
   (`|E_N| ≤ 2`, as `P_N` and `1 - J_0` lie in `[0, 2]`, the first conjunct of
   `ring_quadrature_2`). "Faster than every power of `N` and
   every geometric rate" is `=o` of `N^{-k}` for every `k` and of `r^N` for every `r > 0`, stated
   for `2|J_N(z)|`.
11. **Infinite products as `HasProd`.** The two products of `cor:ring-cascade-error` are typed as
   the existence of their values, `HasProd` (unconditional convergence, the stronger reading),
   with the bound on the difference of the values: no junk `1` of `∏'`. `|ω|` and `arg ω` are those
   of `ω₁ + iω₂`.
12. **The irreducibility of the symbol** is `Irreducible` in `MvPolynomial (Fin d) ℂ`;
   "degree at most one" is `totalDegree ≤ 1`; the quotient clause evaluates the polynomials at real
   points, `ω ↦ (ωᵢ : ℂ)`, and asks the identity where no `D_j` vanishes, at the letter. The number
   `k` of sections is arbitrary, `0` included.
13. **A regular `N`-gon** with centre `c` is the vertex set `{c + wζ^j : j < N}`,
   `ζ = e^{2πi/N}`, `w ≠ 0`, in the plane read as `ℂ` and `ℤ²` as `ℤ[i]`; every regular `N`-gon is
   of this form (a clockwise numbering gives the same set), so quantifying over `c` and `w` covers
   all of them.
14. **What is not typed.** In `def:subsampling-setting`: "`sup_Θ |K̂ - K̂'| ≤ 2 TV(K, K')`"
   (item 3), a claim inside a definition node (chapter 5's precedent); in
   `def:computed-pyramid-levels`: "this is the transform of the continuum level `n`" (Fourier
   inversion, the reading of the definition). It is a one-line skeleton statement if the author
   wants it; the Poisson form is typed (item 8). In `prop:subsampling-discrepancy`(2), "no choice
   of range or index improves it" is the reading of the typed conjuncts.
-/

namespace Pyramids

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal

/-! ## `prop:subsampling-discrepancy` -/

/-- **`prop:subsampling-discrepancy`(3).** There is `C = C(q)` with
`TV(S, κ'_t) ≤ Cρ²(1 + log⁺(1/ρ))` for the five-point and `TV(S, κ'_t) ≤ Cρ²` for the nine-point
stencil, for every `h, t > 0`. -/
theorem subsampling_discrepancy_3 {q : ℕ} (hq : 2 ≤ q) :
    (∃ C : ℝ, ∀ h t : ℝ, 0 < h → 0 < t →
      Summable (fun k => |subsS .five h t q k - coarseMember .five h q t k|) ∧
        kernelTV (subsS .five h t q) (coarseMember .five h q t) ≤
          C * (h / t) ^ 2 * (1 + Real.posLog (1 / (h / t)))) ∧
      ∃ C : ℝ, ∀ h t : ℝ, 0 < h → 0 < t →
        Summable (fun k => |subsS .nine h t q k - coarseMember .nine h q t k|) ∧
          kernelTV (subsS .nine h t q) (coarseMember .nine h q t) ≤ C * (h / t) ^ 2 := by
  sorry

/-- **`prop:subsampling-discrepancy`(4).** For `γ ≥ 2` and either stencil there is `C(q, γ)` with
`TV(S_γ, κ'^{*γ}_t) ≤ C(q, γ)ρ²` for every `h, t > 0`; and, at a fixed `h > 0` with `t = h/ρ`,
`liminf_{ρ → 0} ρ⁻² inf_{t' > 0} sup_{Θ ∈ Π} |Ŝ_γ - (κ̂'_{t'})^γ| > 0`. -/
theorem subsampling_discrepancy_4 (s : PlaneStencil) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ}
    (hγ : 2 ≤ γ) :
    (∃ C : ℝ, ∀ h t : ℝ, 0 < h → 0 < t →
      Summable (fun k => |subsSPow s h t q γ k - kpow (coarseMember s h q t) γ k|) ∧
        kernelTV (subsSPow s h t q γ) (kpow (coarseMember s h q t) γ) ≤ C * (h / t) ^ 2) ∧
      ∀ h : ℝ, 0 < h → ∃ c : ℝ, 0 < c ∧ ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ t' : ℝ, 0 < t' →
        ∃ Θ ∈ phaseBox, c * ρ ^ 2 ≤ ‖gridFourier (subsSPow s h (h / ρ) q γ) Θ -
          gridFourier (coarseMember s h q t') Θ ^ γ‖ := by
  sorry

end Pyramids
