/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.Jet.GridJetFourier

/-!
# `prop:grid-jet`(5): no square root of `δᵢ²` on the axis decays faster than `1/|m|`

Blueprint: `blueprint/src/parts/08-jet.tex`, `prop:grid-jet`. Phase 5, wave 3b. The last two of
the node's ten declarations, `grid_jet_5` and `grid_jet_5_not_little_o`. Their statements are the
skeleton's without its `1 ≤ d`, which neither proof reads (`i : Fin d` already gives it): a
strengthening (2026-11-15).

* **The series of a root** (`exists_root_series`). A square-summable `s` carried by the axis is in
  `ℓ²(ℤ^d)`; Riesz–Fischer gives `F ∈ L²` with coefficients `s`. The coefficients of `F²` are
  `s * s` (`hasSum_gridCoeff_mul`), the kernel of `δᵢ²`, which are those of `-D_{h,i}`; `F²` is
  integrable, so **the uniqueness of the coefficients of integrable functions** gives
  `F² = -D_{h,i}` a.e. The coefficients of `ϑ ↦ conj F(-ϑ)` are `conj s(n) = s(n)`, so
  `F(-ϑ) = conj F(ϑ)` a.e. No representative is named beyond `F`: both facts hold at the same
  `ϑ`, a.e.
* **The band** `A = {ϑ ∈ [-π, π]^d : |ϑᵢ| > π - θ₀}` (`edgeSlab`), `θ₀ = 1/M`, symmetric, of
  volume `2θ₀(2π)^{d-1}` (`volume_edgeSlab`). On it `F` is purely imaginary with
  `|F| = 2h⁻¹|sin(ϑᵢ/2)| ≥ (2/h)cos(θ₀/2)` and `|F(ϑ) - F(-ϑ)| = 2|F(ϑ)|`, so the mean of
  `|F - z|` over `A` is at least `(2/h)cos(θ₀/2)` for every constant `z`.
* **The estimate** (`grid_jet_5_bound`). Split `F = F_low + F_high` at `|m| ≤ M`, with `z` the
  value of `F_low` at `ϑᵢ = π`. On `A`, `|F_low - z| ≤ θ₀(K + (2M + 1)η)`
  (`norm_cexp_sub_neg_one_zpow_le`, `sum_abs_mul_le`); Parseval and `∑_{|m| > M} m⁻² ≤ 2/M`
  (`tsum_tail_inv_sq_le`) bound `∫ |F_high|²` by `2πη²|A|`, and `|x| ≤ (λ + |x|²/λ)/2` with
  `λ = η√(2π)` bounds the mean of `|F_high|` by `η√(2π)`, with no Cauchy–Schwarz.
* **`M → ∞`** (`grid_jet_5`): `2/h ≤ η(2 + √(2π))` for every `η` above the `limsup`.
* **The closing sentence** (`grid_jet_5_not_little_o`): `o(1/|m|)` makes `s` square-summable and
  the `limsup` `0`.
-/

set_option autoImplicit false

namespace Pyramids

open MeasureTheory Set Filter Asymptotics Complex
open scoped Topology ENNReal ComplexConjugate

variable {d : ℕ}

/-! ## Elementary facts -/

/-- A complex number whose square is `-a`, `a ≥ 0`, is purely imaginary, of norm `√a`. -/
theorem re_eq_zero_of_mul_self_eq_neg {w : ℂ} {a : ℝ} (ha : 0 ≤ a) (hw : w * w = -(a : ℂ)) :
    w.re = 0 ∧ ‖w‖ ^ 2 = a := by
  have h1 := congrArg Complex.re hw
  have h2 := congrArg Complex.im hw
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, neg_zero] at h1 h2
  have hre : w.re = 0 := by
    by_contra hne
    have him : w.im = 0 := by
      have : w.re * w.im = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hne
      · exact h
    rw [him] at h1
    have : 0 < w.re * w.re := mul_self_pos.2 hne
    linarith
  refine ⟨hre, ?_⟩
  rw [Complex.sq_norm, Complex.normSq_apply, hre]
  rw [hre] at h1
  linarith

theorem norm_sub_conj_of_re_eq_zero {w : ℂ} (hw : w.re = 0) : ‖w - conj w‖ = 2 * ‖w‖ := by
  have h1 : ‖w - conj w‖ ^ 2 = (2 * ‖w‖) ^ 2 := by
    rw [Complex.sub_conj, mul_pow, Complex.sq_norm, Complex.sq_norm, Complex.normSq_mul,
      Complex.normSq_I, mul_one, Complex.normSq_ofReal, Complex.normSq_apply, hw]
    ring
  exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1

/-- `‖e^{ia} - e^{ib}‖ ≤ |a - b|`. -/
theorem norm_cexp_sub_cexp_le (a b : ℝ) :
    ‖cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I)‖ ≤ |a - b| := by
  have e : cexp ((a : ℂ) * I) - cexp ((b : ℂ) * I) =
      cexp ((b : ℂ) * I) * (cexp (I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := a - b)

theorem gphase_zsmul_zbasis (θ : Fin d → ℝ) (m : ℤ) (i : Fin d) :
    gphase θ (m • zbasis i) = m * θ i := by
  unfold gphase
  simp only [zsmul_zbasis_apply]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- `D_{h,i}(ϑ) = 4(h⁻¹ sin(ϑᵢ/2))²`. -/
theorem axisSymbol_eq_sin_sq (h : ℝ) (i : Fin d) (θ : Fin d → ℝ) :
    axisSymbol h i θ = 4 * (h⁻¹ * Real.sin (θ i / 2)) ^ 2 := by
  have h2 : Real.cos (θ i) = 1 - 2 * Real.sin (θ i / 2) ^ 2 := by
    have := Real.cos_two_mul (θ i / 2)
    rw [show 2 * (θ i / 2) = θ i by ring, Real.cos_sq'] at this
    linarith
  simp only [axisSymbol, gcos, h2]
  ring

/-- Near `±π`: `cos²(θ₀/2) ≤ sin²(x/2)` for `x ∈ [-π, π]` with `|x| > π - θ₀`. -/
theorem cos_sq_le_sin_sq_half {x θ₀ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀1 : θ₀ ≤ 1)
    (hx : x ∈ Icc (-Real.pi) Real.pi) (hx' : Real.pi - θ₀ < |x|) :
    Real.cos (θ₀ / 2) ^ 2 ≤ Real.sin (x / 2) ^ 2 := by
  have hπ := Real.two_le_pi
  have habs : |x| ≤ Real.pi := abs_le.2 ⟨hx.1, hx.2⟩
  have hs : Real.sin (x / 2) ^ 2 = Real.sin (|x| / 2) ^ 2 := by
    rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]
    · rw [h1, neg_div, Real.sin_neg, neg_sq]
  rw [hs, ← Real.cos_pi_div_two_sub]
  have hc0 : 0 ≤ Real.cos (θ₀ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hle : Real.cos (θ₀ / 2) ≤ Real.cos (Real.pi / 2 - |x| / 2) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  exact pow_le_pow_left₀ hc0 hle 2

/-- On `|x| > π - θ₀`, `x ∈ [-π, π]`: `|e^{imx} - (-1)^m| ≤ |m|θ₀`. -/
theorem norm_cexp_sub_neg_one_zpow_le {x θ₀ : ℝ} (hx : x ∈ Icc (-Real.pi) Real.pi)
    (hx' : Real.pi - θ₀ < |x|) (m : ℤ) :
    ‖cexp ((((m : ℝ) * x : ℝ) : ℂ) * I) - (-1 : ℂ) ^ m‖ ≤ |(m : ℝ)| * θ₀ := by
  rcases le_or_gt 0 x with h0 | h0
  · have e : (-1 : ℂ) ^ m = cexp ((((m : ℝ) * Real.pi : ℝ) : ℂ) * I) := by
      rw [← cexp_int_mul_pi_I]
      congr 1
      push_cast
      ring
    rw [e]
    refine (norm_cexp_sub_cexp_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg h0] at hx'
    rw [abs_le]
    constructor <;> linarith [hx.2]
  · have e : (-1 : ℂ) ^ m = cexp ((((m : ℝ) * (-Real.pi) : ℝ) : ℂ) * I) := by
      rw [← neg_one_zpow_neg' m, ← cexp_int_mul_pi_I]
      congr 1
      push_cast
      ring
    rw [e]
    refine (norm_cexp_sub_cexp_le _ _).trans ?_
    rw [← mul_sub, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_neg h0] at hx'
    rw [abs_le]
    constructor <;> linarith [hx.1]

/-- `∑_{|m| > M} 1/m² ≤ 2/M`. -/
theorem tsum_tail_inv_sq_le {M : ℕ} (hM : 1 ≤ M) :
    ∑' m : ℤ, (if m ∈ Finset.Icc (-(M : ℤ)) M then 0 else 1 / (m : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  set u : ℤ → ℝ := fun m => if m ∈ Finset.Icc (-(M : ℤ)) M then 0 else 1 / (m : ℝ) ^ 2 with hu
  set v : ℕ → ℝ := fun k => if k ≤ M then 0 else 1 / (k : ℝ) ^ 2 with hv
  have hpos : ∀ k : ℕ, u k = v k := by
    intro k
    simp only [hu, hv, Finset.mem_Icc]
    by_cases hk : k ≤ M
    · rw [if_pos ⟨by omega, by exact_mod_cast hk⟩, if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
      push_cast
      rfl
  have hneg : ∀ k : ℕ, u (-((k : ℤ) + 1)) = v (k + 1) := by
    intro k
    simp only [hu, hv, Finset.mem_Icc]
    by_cases hk : k + 1 ≤ M
    · rw [if_pos ⟨by omega, by omega⟩, if_pos hk]
    · rw [if_neg (by omega), if_neg hk]
      push_cast
      ring
  have hv0 : ∀ k, 0 ≤ v k := fun k => by simp only [hv]; split_ifs <;> positivity
  have hvs : Summable v := by
    refine Summable.of_nonneg_of_le hv0 (fun k => ?_) (Real.summable_one_div_nat_pow.2 one_lt_two)
    simp only [hv]
    split_ifs
    · positivity
    · exact le_rfl
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range (N + M + 1), v k ≤ 1 / M - 1 / ((N : ℝ) + M) := by
    intro N
    induction N with
    | zero =>
      rw [Finset.sum_eq_zero fun k hk => by
        simp only [hv]; rw [if_pos (by simp at hk; omega)]]
      simp
    | succ N ih =>
      rw [show N + 1 + M + 1 = (N + M + 1) + 1 by ring, Finset.sum_range_succ]
      have hvN : v (N + M + 1) = 1 / ((N : ℝ) + M + 1) ^ 2 := by
        simp only [hv]; rw [if_neg (by omega)]; push_cast; ring
      rw [hvN]
      have hx : (0 : ℝ) < (N : ℝ) + M := by positivity
      have key : 1 / ((N : ℝ) + M + 1) ^ 2 ≤ 1 / ((N : ℝ) + M) - 1 / ((N : ℝ) + M + 1) := by
        rw [div_sub_div _ _ hx.ne' (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      push_cast
      rw [show (N : ℝ) + 1 + M = N + M + 1 by ring]
      linarith
  have hle : ∀ n, ∑ k ∈ Finset.range n, v k ≤ 1 / M := by
    intro n
    calc ∑ k ∈ Finset.range n, v k ≤ ∑ k ∈ Finset.range (n + M + 1), v k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun k _ _ => hv0 k
      _ ≤ 1 / M - 1 / ((n : ℝ) + M) := hpart n
      _ ≤ 1 / M := by
          have : (0 : ℝ) < (n : ℝ) + M := by positivity
          have : 0 < 1 / ((n : ℝ) + M) := by positivity
          linarith
  have htv : ∑' k, v k ≤ 1 / M := Real.tsum_le_of_sum_range_le hv0 hle
  have htv' : ∑' k, v (k + 1) ≤ 1 / M := by
    rw [hvs.tsum_eq_zero_add] at htv
    have : v 0 = 0 := by simp only [hv]; rw [if_pos (Nat.zero_le _)]
    linarith
  have h1 : Summable fun n : ℕ => u n := hvs.congr fun k => (hpos k).symm
  have h2 : Summable fun n : ℕ => u (-((n : ℤ) + 1)) :=
    ((summable_nat_add_iff 1).2 hvs).congr fun k => (hneg k).symm
  change ∑' m, u m ≤ 2 / (M : ℝ)
  rw [tsum_of_nat_of_neg_add_one h1 h2]
  simp only [hpos, hneg]
  have : (2 : ℝ) / M = 1 / M + 1 / M := by ring
  linarith

/-! ## The band near `ϑᵢ = ±π` -/

/-- The band `{x ∈ [-π, π] : |x| > π - θ₀}`. -/
def edgeBand (θ₀ : ℝ) : Set ℝ := {x | x ∈ Icc (-Real.pi) Real.pi ∧ Real.pi - θ₀ < |x|}

/-- The slab of `[-π, π]^d` where the `i`-th phase lies in `edgeBand θ₀`. -/
def edgeSlab (i : Fin d) (θ₀ : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun j => if j = i then edgeBand θ₀ else Icc (-Real.pi) Real.pi

theorem edgeBand_eq {θ₀ : ℝ} (h1 : θ₀ ≤ Real.pi) :
    edgeBand θ₀ = Ico (-Real.pi) (-(Real.pi - θ₀)) ∪ Ioc (Real.pi - θ₀) Real.pi := by
  ext x
  simp only [edgeBand, mem_setOf_eq, mem_Icc, mem_union, mem_Ico, mem_Ioc]
  constructor
  · rintro ⟨⟨h2, h3⟩, h4⟩
    rcases abs_cases x with ⟨hx, _⟩ | ⟨hx, _⟩
    · right; rw [hx] at h4; exact ⟨h4, h3⟩
    · left; rw [hx] at h4; exact ⟨h2, by linarith⟩
  · rintro (⟨h2, h3⟩ | ⟨h2, h3⟩)
    · refine ⟨⟨h2, by linarith⟩, ?_⟩
      rw [abs_of_neg (by linarith)]
      linarith
    · refine ⟨⟨by linarith, h3⟩, ?_⟩
      rw [abs_of_pos (by linarith)]
      exact h2

theorem measurableSet_edgeBand {θ₀ : ℝ} (h1 : θ₀ ≤ Real.pi) : MeasurableSet (edgeBand θ₀) := by
  rw [edgeBand_eq h1]
  exact measurableSet_Ico.union measurableSet_Ioc

theorem volume_edgeBand {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ Real.pi) :
    volume (edgeBand θ₀) = ENNReal.ofReal (2 * θ₀) := by
  rw [edgeBand_eq h1, measure_union _ measurableSet_Ioc, Real.volume_Ico, Real.volume_Ioc,
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  · congr 1
    ring
  · rw [Set.disjoint_left]
    rintro x ⟨_, hx⟩ ⟨hx', _⟩
    linarith

theorem measurableSet_edgeSlab (i : Fin d) {θ₀ : ℝ} (h1 : θ₀ ≤ Real.pi) :
    MeasurableSet (edgeSlab i θ₀) :=
  MeasurableSet.univ_pi fun j => by
    split_ifs
    · exact measurableSet_edgeBand h1
    · exact measurableSet_Icc

theorem edgeSlab_subset (i : Fin d) (θ₀ : ℝ) : edgeSlab i θ₀ ⊆ phaseCube d := by
  intro θ hθ j _
  have := hθ j (mem_univ j)
  simp only at this ⊢
  split_ifs at this with hj
  · exact this.1
  · exact this

theorem neg_edgeSlab (i : Fin d) (θ₀ : ℝ) : -edgeSlab i θ₀ = edgeSlab i θ₀ := by
  ext θ
  simp only [edgeSlab, Set.mem_neg, Set.mem_pi, mem_univ, true_implies, Pi.neg_apply]
  refine forall_congr' fun j => ?_
  split_ifs
  · simp only [edgeBand, mem_setOf_eq, mem_Icc, abs_neg]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩
  · simp only [mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_edgeSlab (i : Fin d) {θ₀ : ℝ} (h0 : 0 < θ₀) (h1 : θ₀ ≤ Real.pi) :
    (volume (edgeSlab i θ₀)).toReal = 2 * θ₀ * (2 * Real.pi) ^ (d - 1) := by
  rw [edgeSlab, volume_pi_pi, ENNReal.toReal_prod, Fintype.prod_eq_mul_prod_compl i, if_pos rfl,
    volume_edgeBand h0 h1, ENNReal.toReal_ofReal (by positivity)]
  rw [Finset.prod_congr rfl (fun j hj => by
      rw [if_neg (by simpa using hj), Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]),
    Finset.prod_const, Finset.card_compl, Finset.card_singleton, Fintype.card_fin]
  ring

/-! ## The bound at one band -/

/-- `∑_{|m| ≤ M} |m||s(meᵢ)| ≤ K + (2M + 1)η` when `|m||s(meᵢ)| ≤ η` for `|m| > N₀`, `N₀ ≤ M`. -/
theorem sum_abs_mul_le {s : ℤ → ℝ} {η : ℝ} {N₀ M : ℕ} (hM : N₀ ≤ M)
    (hdec : ∀ m : ℤ, (N₀ : ℤ) < |m| → |(m : ℝ)| * |s m| ≤ η) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, |(m : ℝ)| * |s m| ≤
      (∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, |(m : ℝ)| * |s m|) + (2 * M + 1) * η := by
  classical
  have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) M, |(m : ℝ)| * |s m| ≤
      (if m ∈ Finset.Icc (-(N₀ : ℤ)) N₀ then |(m : ℝ)| * |s m| else 0) + η := by
    intro m _
    split_ifs with hm
    · have : 0 ≤ η := (mul_nonneg (abs_nonneg _) (abs_nonneg _)).trans
        (hdec (N₀ + 1) (by rw [abs_of_nonneg (by positivity)]; omega))
      linarith
    · have : (N₀ : ℤ) < |m| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        rcases hm with hm | hm
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      rw [zero_add]
      exact hdec m this
  refine (Finset.sum_le_sum hterm).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_const, Int.card_Icc,
    Finset.inter_eq_right.2 (Finset.Icc_subset_Icc (by omega) (by omega)), nsmul_eq_mul]
  congr 1
  rw [show (M : ℤ) + 1 - -(M : ℤ) = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]
  push_cast
  ring

/-- **The estimate at the band of width `1/M`**: with the data of `grid_jet_5`, a representative
`F` of the series of `s` with `F² = -D_{h,i}` and `F(-ϑ) = conj F(ϑ)` almost everywhere,
`(2/h) cos(1/(2M)) ≤ (K + (2M + 1)η)/M + η√(2π)`. -/
theorem grid_jet_5_bound {h : ℝ} (hh : 0 < h) (i : Fin d) {s : Zd d → ℝ}
    (hs : IsAxisCarried i s) {F : (Fin d → ℝ) → ℂ}
    (hF : MemLp F 2 (volume.restrict (phaseCube d))) (hFc : ∀ n, gridCoeff F n = s n)
    (hsq : ∀ᵐ θ ∂(volume.restrict (phaseCube d)), F θ * F θ = -((axisSymbol h i θ : ℝ) : ℂ))
    (hrefl : ∀ᵐ θ ∂(volume.restrict (phaseCube d)), conj (F (-θ)) = F θ)
    {η : ℝ} (hη : 0 < η) {N₀ M : ℕ} (hM : N₀ ≤ M) (hM1 : 1 ≤ M)
    (hdec : ∀ m : ℤ, (N₀ : ℤ) < |m| → |(m : ℝ)| * |s (m • zbasis i)| ≤ η) :
    2 / h * Real.cos (1 / (2 * M)) ≤
      ((∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, |(m : ℝ)| * |s (m • zbasis i)|) + (2 * M + 1) * η) /
        M + η * Real.sqrt (2 * Real.pi) := by
  classical
  have hπ := Real.pi_pos
  have hπ2 := Real.two_le_pi
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM1
  set θ₀ : ℝ := 1 / M with hθ₀
  have hθ₀pos : 0 < θ₀ := by positivity
  have hθ₀le : θ₀ ≤ 1 := by
    rw [hθ₀, div_le_one hMpos]; exact_mod_cast hM1
  have hθ₀π : θ₀ ≤ Real.pi := by linarith
  set K : ℝ := ∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, |(m : ℝ)| * |s (m • zbasis i)| with hK
  set c : ℝ := 2 / h * Real.cos (θ₀ / 2) with hc
  set c₁ : ℝ := θ₀ * (K + (2 * M + 1) * η) with hc₁
  set lam : ℝ := η * Real.sqrt (2 * Real.pi) with hlam
  have hlam0 : 0 < lam := by positivity
  set A := edgeSlab i θ₀ with hA
  have hAm : MeasurableSet A := measurableSet_edgeSlab i hθ₀π
  have hAsub : A ⊆ phaseCube d := edgeSlab_subset i θ₀
  set vA : ℝ := (volume A).toReal with hvA
  have hvAeq : vA = 2 * θ₀ * (2 * Real.pi) ^ (d - 1) := volume_edgeSlab i hθ₀pos hθ₀π
  have hvApos : 0 < vA := by rw [hvAeq]; positivity
  have hd1 : d - 1 + 1 = d := Nat.sub_add_cancel (Fin.pos i)
  have hAreal : (volume.restrict A).real univ = vA := by
    rw [measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter]
  have hAfin : IsFiniteMeasure (volume.restrict A) := by
    refine isFiniteMeasure_restrict.2 ?_
    exact (lt_of_le_of_lt (measure_mono hAsub)
      ((isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top)).ne
  have hmono : volume.restrict A ≤ volume.restrict (phaseCube d) :=
    Measure.restrict_mono hAsub le_rfl
  have hFi : Integrable F (volume.restrict (phaseCube d)) := integrable_of_memLp_two hF
  have hFiA : Integrable F (volume.restrict A) := hFi.mono_measure hmono
  -- the low part and the constant
  obtain ⟨FL, hFL⟩ : ∃ FL : (Fin d → ℝ) → ℂ, FL = fun θ => ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      (s (m • zbasis i) : ℂ) * cexp (((gphase θ (m • zbasis i) : ℝ) : ℂ) * I) := ⟨_, rfl⟩
  set z : ℂ := ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (s (m • zbasis i) : ℂ) * (-1 : ℂ) ^ m with hz
  have hterm_int : ∀ m : ℤ, Integrable (fun θ => (s (m • zbasis i) : ℂ) *
      cexp (((gphase θ (m • zbasis i) : ℝ) : ℂ) * I)) (volume.restrict (phaseCube d)) :=
    fun m => (integrable_const _).mul_bdd (c := 1) (Continuous.aestronglyMeasurable
      (by fun_prop)) (Eventually.of_forall fun θ => (Complex.norm_exp_ofReal_mul_I _).le)
  have hFLc : Continuous FL := by
    rw [hFL]
    exact continuous_finsetSum _ fun m _ => by fun_prop
  have hFLL : MemLp FL 2 (volume.restrict (phaseCube d)) := by
    refine MemLp.of_bound hFLc.aestronglyMeasurable
      (∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖(s (m • zbasis i) : ℂ)‖) (Eventually.of_forall fun θ => ?_)
    rw [hFL]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hFHL : MemLp (fun θ => F θ - FL θ) 2 (volume.restrict (phaseCube d)) := hF.sub hFLL
  -- coefficients of the high part
  have hcFL : ∀ n, gridCoeff FL n = ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      (s (m • zbasis i) : ℂ) * (if n = m • zbasis i then 1 else 0) := by
    intro n
    rw [hFL, gridCoeff_finset_sum _ fun m _ => hterm_int m]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [gridCoeff_const_mul, gridCoeff_cexp]
  have hcFH : ∀ n, gridCoeff (fun θ => F θ - FL θ) n = (s n : ℂ) - ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
      (s (m • zbasis i) : ℂ) * (if n = m • zbasis i then 1 else 0) := by
    intro n
    rw [gridCoeff_sub hFi (integrable_of_memLp_two hFLL), hFc, hcFL]
  have hoff : ∀ n, n ∉ Set.range (fun m : ℤ => m • zbasis (d := d) i) →
      ‖gridCoeff (fun θ => F θ - FL θ) n‖ ^ 2 = 0 := by
    intro n hn
    have hs0 : s n = 0 := by
      by_contra h0
      obtain ⟨m, hm⟩ := hs n h0
      exact hn ⟨m, hm.symm⟩
    rw [hcFH, hs0, Finset.sum_eq_zero fun m _ => by
      rw [if_neg fun h' => hn ⟨m, h'.symm⟩, mul_zero]]
    simp
  have hon : ∀ m : ℤ, ‖gridCoeff (fun θ => F θ - FL θ) (m • zbasis i)‖ ^ 2 =
      if m ∈ Finset.Icc (-(M : ℤ)) M then 0 else s (m • zbasis i) ^ 2 := by
    intro m
    have hinj : ∀ m' : ℤ, (m • zbasis (d := d) i = m' • zbasis i) ↔ m = m' := fun m' =>
      (zsmul_zbasis_injective i).eq_iff
    rw [hcFH]
    simp only [hinj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
    split_ifs
    · simp
    · simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpars := hasSum_sq_gridCoeff hFHL
  have hparsZ := (Function.Injective.hasSum_iff (zsmul_zbasis_injective i) hoff).2 hpars
  simp only [Function.comp_def, hon] at hparsZ
  -- the tail bound
  set u : ℤ → ℝ := fun m => if m ∈ Finset.Icc (-(M : ℤ)) M then 0 else 1 / (m : ℝ) ^ 2 with hu
  have hus : Summable u := by
    refine Summable.of_nonneg_of_le (fun m => by simp only [hu]; split_ifs <;> positivity)
      (fun m => ?_) (Real.summable_one_div_int_pow.2 one_lt_two)
    simp only [hu]
    split_ifs
    · positivity
    · exact le_rfl
  have hpt : ∀ m : ℤ, (if m ∈ Finset.Icc (-(M : ℤ)) M then 0 else s (m • zbasis i) ^ 2) ≤
      η ^ 2 * u m := by
    intro m
    simp only [hu]
    split_ifs with hm
    · simp
    · have hlt : (N₀ : ℤ) < |m| := by
        rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hm
        rcases hm with hm | hm
        · rw [abs_of_neg (by omega)]; omega
        · rw [abs_of_pos (by omega)]; omega
      have hb := hdec m hlt
      have hm0 : (m : ℝ) ≠ 0 := by
        have : m ≠ 0 := by rintro rfl; rw [abs_zero] at hlt; omega
        exact_mod_cast this
      have hm2 : 0 < (m : ℝ) ^ 2 := by positivity
      rw [mul_one_div, le_div_iff₀ hm2]
      have : (|(m : ℝ)| * |s (m • zbasis i)|) ^ 2 ≤ η ^ 2 :=
        pow_le_pow_left₀ (by positivity) hb 2
      rw [mul_pow, sq_abs, sq_abs] at this
      linarith
  have hIH : (((2 * Real.pi) ^ d)⁻¹) * ∫ θ in phaseCube d, ‖F θ - FL θ‖ ^ 2 ≤ η ^ 2 * (2 / M) :=
    (hasSum_le hpt hparsZ (hus.hasSum.mul_left (η ^ 2))).trans
      (mul_le_mul_of_nonneg_left (tsum_tail_inv_sq_le hM1) (by positivity))
  have hIH' : ∫ θ in phaseCube d, ‖F θ - FL θ‖ ^ 2 ≤ lam ^ 2 * vA := by
    have h2π : (0 : ℝ) < (2 * Real.pi) ^ d := by positivity
    rw [inv_mul_le_iff₀ h2π] at hIH
    refine hIH.trans (le_of_eq ?_)
    have hpow : (2 * Real.pi) ^ d = (2 * Real.pi) * (2 * Real.pi) ^ (d - 1) := by
      rw [← pow_succ', hd1]
    rw [hlam, hvAeq, hθ₀, show (η * Real.sqrt (2 * Real.pi)) ^ 2 = η ^ 2 * (2 * Real.pi) by
      rw [mul_pow, Real.sq_sqrt (by positivity)], hpow]
    ring
  -- the integrals over `A`
  have hFHi2 : Integrable (fun θ => ‖F θ - FL θ‖ ^ 2) (volume.restrict (phaseCube d)) :=
    (memLp_two_iff_integrable_sq_norm hFHL.1).1 hFHL
  have hFHiA : Integrable (fun θ => F θ - FL θ) (volume.restrict A) :=
    (integrable_of_memLp_two hFHL).mono_measure hmono
  have hFLiA : Integrable FL (volume.restrict A) :=
    (integrable_of_memLp_two hFLL).mono_measure hmono
  have hFzA : Integrable (fun θ => ‖F θ - z‖) (volume.restrict A) :=
    (hFiA.sub (integrable_const z)).norm
  have hFnegzA : Integrable (fun θ => ‖F (-θ) - z‖) (volume.restrict A) := by
    have := (measurePreserving_neg_restrict hAm (neg_edgeSlab i θ₀)).integrable_comp_emb
      (MeasurableEquiv.neg (Fin d → ℝ)).measurableEmbedding (g := fun θ => ‖F θ - z‖)
    exact this.2 hFzA
  -- lower bound
  have hlow : 2 * c * vA ≤ 2 * ∫ θ in A, ‖F θ - z‖ := by
    have hsym : ∫ θ in A, ‖F (-θ) - z‖ = ∫ θ in A, ‖F θ - z‖ :=
      setIntegral_comp_neg hAm (neg_edgeSlab i θ₀) (fun θ => ‖F θ - z‖)
    have hsum : ∫ θ in A, (‖F θ - z‖ + ‖F (-θ) - z‖) = 2 * ∫ θ in A, ‖F θ - z‖ := by
      rw [integral_add hFzA hFnegzA, hsym]; ring
    rw [← hsum]
    have hconst : ∫ θ in A, (2 * c) = 2 * c * vA := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def]; ring
    rw [← hconst]
    refine integral_mono_ae (integrable_const _) (hFzA.add hFnegzA) ?_
    have hsqA := ae_restrict_of_ae_restrict_of_subset hAsub hsq
    have hreflA := ae_restrict_of_ae_restrict_of_subset hAsub hrefl
    filter_upwards [hsqA, hreflA, ae_restrict_mem hAm] with θ h1 h2 h3
    have hθi : θ i ∈ edgeBand θ₀ := by
      have := h3 i (mem_univ i)
      simpa using this
    obtain ⟨hre, hnorm⟩ := re_eq_zero_of_mul_self_eq_neg (axisSymbol_nonneg h i θ) h1
    have hneg : F (-θ) = conj (F θ) := by rw [← h2, Complex.conj_conj]
    have hc0 : 0 ≤ c := by
      rw [hc]
      exact mul_nonneg (by positivity) (Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
    have hcF : c ≤ ‖F θ‖ := by
      refine (pow_le_pow_iff_left₀ hc0 (norm_nonneg _) two_ne_zero).1 ?_
      rw [hnorm, axisSymbol_eq_sin_sq, hc, mul_pow, mul_pow]
      have := cos_sq_le_sin_sq_half hθ₀pos hθ₀le hθi.1 hθi.2
      have hh2 : 0 < (h⁻¹) ^ 2 := by positivity
      rw [show (2 / h) ^ 2 = 4 * (h⁻¹) ^ 2 by rw [div_eq_mul_inv, mul_pow]; norm_num]
      have := mul_le_mul_of_nonneg_left this hh2.le
      linarith
    have htri := norm_sub_le_norm_sub_add_norm_sub (F θ) z (F (-θ))
    rw [norm_sub_rev z, hneg, norm_sub_conj_of_re_eq_zero hre] at htri
    rw [hneg]
    linarith
  -- upper bound
  have hlowpart : ∀ θ ∈ A, ‖FL θ - z‖ ≤ c₁ := by
    intro θ hθ
    have hθi : θ i ∈ edgeBand θ₀ := by
      have := hθ i (mem_univ i)
      simpa using this
    have e : FL θ - z = ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (s (m • zbasis i) : ℂ) *
        (cexp ((((m : ℝ) * θ i : ℝ) : ℂ) * I) - (-1 : ℂ) ^ m) := by
      rw [hFL, hz, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [gphase_zsmul_zbasis, mul_sub]
    rw [e]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.Icc (-(M : ℤ)) M, ‖(s (m • zbasis i) : ℂ) *
          (cexp ((((m : ℝ) * θ i : ℝ) : ℂ) * I) - (-1 : ℂ) ^ m)‖
        ≤ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, θ₀ * (|(m : ℝ)| * |s (m • zbasis i)|) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have := norm_cexp_sub_neg_one_zpow_le hθi.1 hθi.2 m
          nlinarith [abs_nonneg (s (m • zbasis i))]
      _ = θ₀ * ∑ m ∈ Finset.Icc (-(M : ℤ)) M, |(m : ℝ)| * |s (m • zbasis i)| := by
          rw [Finset.mul_sum]
      _ ≤ c₁ := by
          rw [hc₁]
          exact mul_le_mul_of_nonneg_left
            (sum_abs_mul_le (s := fun m => s (m • zbasis i)) hM hdec) hθ₀pos.le
  have hup1 : ∫ θ in A, ‖F θ - z‖ ≤ ∫ θ in A, (‖FL θ - z‖ + ‖F θ - FL θ‖) :=
    integral_mono hFzA ((hFLiA.sub (integrable_const z)).norm.add hFHiA.norm) fun θ => by
      have := norm_add_le (FL θ - z) (F θ - FL θ)
      rw [show FL θ - z + (F θ - FL θ) = F θ - z by ring] at this
      exact this
  have hup2 : ∫ θ in A, ‖FL θ - z‖ ≤ c₁ * vA := by
    have : ∫ θ in A, ‖FL θ - z‖ ≤ ∫ θ in A, c₁ :=
      integral_mono_ae (hFLiA.sub (integrable_const z)).norm (integrable_const _)
        ((ae_restrict_mem hAm).mono fun θ hθ => hlowpart θ hθ)
    rw [setIntegral_const, smul_eq_mul, measureReal_def] at this
    linarith
  have hup3 : ∫ θ in A, ‖F θ - FL θ‖ ≤ lam * vA := by
    have hFH2A : Integrable (fun θ => ‖F θ - FL θ‖ ^ 2) (volume.restrict A) :=
      hFHi2.mono_measure hmono
    have h1 : ∫ θ in A, ‖F θ - FL θ‖ ≤ ∫ θ in A, (lam / 2 + ‖F θ - FL θ‖ ^ 2 / (2 * lam)) := by
      refine integral_mono hFHiA.norm ((integrable_const _).add (hFH2A.div_const _)) fun θ => ?_
      have := sq_nonneg (‖F θ - FL θ‖ - lam)
      simp only
      rw [div_add_div _ _ two_ne_zero (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    have h2 : ∫ θ in A, ‖F θ - FL θ‖ ^ 2 ≤ ∫ θ in phaseCube d, ‖F θ - FL θ‖ ^ 2 :=
      setIntegral_mono_set hFHi2 (Eventually.of_forall fun θ => by positivity)
        (Eventually.of_forall hAsub)
    rw [integral_add (integrable_const _) (hFH2A.div_const _), setIntegral_const, smul_eq_mul,
      integral_div, measureReal_def] at h1
    rw [← hvA] at h1
    have h3 : (∫ θ in A, ‖F θ - FL θ‖ ^ 2) / (2 * lam) ≤ lam ^ 2 * vA / (2 * lam) :=
      div_le_div_of_nonneg_right (h2.trans hIH') (by positivity)
    have h4 : lam ^ 2 * vA / (2 * lam) = lam * vA / 2 := by field_simp
    linarith
  -- conclusion
  have hsplit : ∫ θ in A, (‖FL θ - z‖ + ‖F θ - FL θ‖) =
      (∫ θ in A, ‖FL θ - z‖) + ∫ θ in A, ‖F θ - FL θ‖ :=
    integral_add (hFLiA.sub (integrable_const z)).norm hFHiA.norm
  have hfinal : c * vA ≤ (c₁ + lam) * vA := by linarith
  have hcc : c ≤ c₁ + lam := le_of_mul_le_mul_right hfinal hvApos
  have e1 : c = 2 / h * Real.cos (1 / (2 * M)) := by
    rw [hc, hθ₀]; congr 2; ring
  have e2 : c₁ = (K + (2 * M + 1) * η) / M := by rw [hc₁, hθ₀]; ring
  rw [← e1, ← e2]
  exact hcc

/-! ## Clause (5) -/

/-- The series of a real kernel `s` with `s * s` the kernel of `δᵢ²` is, almost everywhere, a
purely imaginary square root of `-D_{h,i}` with `F(-ϑ) = conj F(ϑ)`. -/
theorem exists_root_series {h : ℝ} (i : Fin d) {s : Zd d → ℝ} (hs : IsAxisCarried i s)
    (hs2 : Summable fun m : ℤ => s (m • zbasis i) ^ 2) (hss : kconv s s = secondDiffKernel h i) :
    ∃ F : (Fin d → ℝ) → ℂ, MemLp F 2 (volume.restrict (phaseCube d)) ∧
      (∀ n, gridCoeff F n = s n) ∧
      (∀ᵐ θ ∂(volume.restrict (phaseCube d)), F θ * F θ = -((axisSymbol h i θ : ℝ) : ℂ)) ∧
      ∀ᵐ θ ∂(volume.restrict (phaseCube d)), conj (F (-θ)) = F θ := by
  have hsZ : Summable fun n => ‖(s n : ℂ)‖ ^ 2 := by
    have h1 : Summable ((fun n => ‖(s n : ℂ)‖ ^ 2) ∘ fun m : ℤ => m • zbasis (d := d) i) :=
      hs2.congr fun m => by simp [Complex.norm_real, sq_abs]
    refine (Function.Injective.summable_iff (zsmul_zbasis_injective i) (fun n hn => ?_)).1 h1
    have : s n = 0 := by
      by_contra h0
      obtain ⟨m, hm⟩ := hs n h0
      exact hn ⟨m, hm.symm⟩
    simp [this]
  have hsl : Memℓp (fun n => (s n : ℂ)) 2 := memℓp_gen (hsZ.congr fun n => by
    rw [show (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast])
  obtain ⟨F, hF, hFc⟩ := exists_gridCoeff_eq _ hsl
  have hFi := integrable_of_memLp_two hF
  refine ⟨F, hF, hFc, ?_, ?_⟩
  · have hFF : ∀ n, gridCoeff (fun θ => F θ * F θ) n =
        gridCoeff (fun θ => -((axisSymbol h i θ : ℝ) : ℂ)) n := by
      intro n
      rw [gridCoeff_neg_axisSymbol]
      have h1 := hasSum_gridCoeff_mul hF hF n
      simp only [hFc] at h1
      have h2 : HasSum (fun m => ((s m * s (n - m) : ℝ) : ℂ))
          (gridCoeff (fun θ => F θ * F θ) n) := by
        convert h1 using 1
        funext m
        push_cast
        rfl
      rw [← congrFun hss n, kconv, Complex.ofReal_tsum]
      exact h2.tsum_eq.symm
    have hD : Integrable (fun θ => -((axisSymbol h i θ : ℝ) : ℂ)) (volume.restrict (phaseCube d)) :=
      Integrable.of_bound (Continuous.aestronglyMeasurable (by
        have := continuous_axisSymbol h i; fun_prop)) (4 * (h ^ 2)⁻¹)
        (Eventually.of_forall fun θ => by
          rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (axisSymbol_nonneg h i θ)]
          unfold axisSymbol gcos
          have := Real.neg_one_le_cos (θ i)
          have : 0 ≤ (h ^ 2)⁻¹ := by positivity
          nlinarith)
    exact ae_eq_of_gridCoeff_eq (hF.integrable_mul hF) hD hFF
  · have hmp := measurePreserving_neg_restrict (measurableSet_phaseCube (d := d)) neg_phaseCube
    have hG : MemLp (fun θ => conj (F (-θ))) 2 (volume.restrict (phaseCube d)) :=
      memLp_two_conj (hF.comp_measurePreserving hmp)
    refine ae_eq_of_gridCoeff_eq (integrable_of_memLp_two hG) hFi fun n => ?_
    rw [gridCoeff_conj, gridCoeff_comp_neg, neg_neg, hFc, Complex.conj_ofReal]

/-- **`prop:grid-jet`(5)**, no faster decay: a real square-summable kernel `s` carried by the
`i`-th axis with `s * s` the kernel of `δᵢ²` has
`limsup_{|m| → ∞} |m||s(meᵢ)| ≥ 2/((2 + √(2π))h)`. -/
theorem grid_jet_5 {h : ℝ} (hh : 0 < h) (i : Fin d) (s : Zd d → ℝ)
    (hs : IsAxisCarried i s) (hs2 : Summable fun m : ℤ => s (m • zbasis i) ^ 2)
    (hss : kconv s s = secondDiffKernel h i) :
    ENNReal.ofReal (2 / ((2 + Real.sqrt (2 * Real.pi)) * h)) ≤
      limsup (fun m : ℤ => ENNReal.ofReal (|(m : ℝ)| * |s (m • zbasis i)|)) cofinite := by
  obtain ⟨F, hF, hFc, hsq, hrefl⟩ := exists_root_series i hs hs2 hss
  have core : ∀ η : ℝ, 0 < η → ∀ N₀ : ℕ,
      (∀ m : ℤ, (N₀ : ℤ) < |m| → |(m : ℝ)| * |s (m • zbasis i)| ≤ η) →
      2 / h ≤ η * (2 + Real.sqrt (2 * Real.pi)) := by
    intro η hη N₀ hdec
    set K : ℝ := ∑ m ∈ Finset.Icc (-(N₀ : ℤ)) N₀, |(m : ℝ)| * |s (m • zbasis i)|
    have hb : ∀ M : ℕ, N₀ + 1 ≤ M → 2 / h * Real.cos (1 / (2 * M)) ≤
        (K + (2 * M + 1) * η) / M + η * Real.sqrt (2 * Real.pi) := fun M hM =>
      grid_jet_5_bound hh i hs hF hFc hsq hrefl hη (by omega) (by omega) hdec
    have hL : Tendsto (fun M : ℕ => 2 / h * Real.cos (1 / (2 * M))) atTop (𝓝 (2 / h)) := by
      have h0 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) / M) atTop (𝓝 0) :=
        tendsto_const_div_atTop_nhds_zero_nat _
      have h1 := (Real.continuous_cos.tendsto 0).comp h0
      rw [Real.cos_zero] at h1
      have h2 := h1.const_mul (2 / h)
      rw [mul_one] at h2
      refine h2.congr fun M => ?_
      simp only [Function.comp_apply]
      congr 2
      ring
    have hR : Tendsto (fun M : ℕ => (K + (2 * M + 1) * η) / M + η * Real.sqrt (2 * Real.pi))
        atTop (𝓝 (2 * η + η * Real.sqrt (2 * Real.pi))) := by
      have h0 : Tendsto (fun M : ℕ => K / M + 2 * η + η / M) atTop (𝓝 (0 + 2 * η + 0)) :=
        ((tendsto_const_div_atTop_nhds_zero_nat K).add tendsto_const_nhds).add
          (tendsto_const_div_atTop_nhds_zero_nat η)
      rw [zero_add, add_zero] at h0
      refine (h0.add tendsto_const_nhds).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have : (M : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    have := le_of_tendsto_of_tendsto hL hR (eventually_atTop.2 ⟨N₀ + 1, hb⟩)
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨η', hη'1, hη'2⟩ := exists_between hcon
  have hη'top : η' ≠ ⊤ := ne_top_of_lt hη'2
  have hη'pos : 0 < η'.toReal :=
    ENNReal.toReal_pos (zero_le.trans_lt hη'1).ne' hη'top
  have hev := eventually_lt_of_limsup_lt hη'1
  rw [eventually_cofinite] at hev
  obtain ⟨N, hN⟩ := (hev.image fun m : ℤ => m.natAbs).bddAbove
  have hdec : ∀ m : ℤ, (N : ℤ) < |m| → |(m : ℝ)| * |s (m • zbasis i)| ≤ η'.toReal := by
    intro m hm
    have hmem : ¬ ¬ ENNReal.ofReal (|(m : ℝ)| * |s (m • zbasis i)|) < η' := by
      intro hx
      have := hN ⟨m, hx, rfl⟩
      simp only at this
      rw [← Int.natCast_natAbs] at hm
      omega
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (by positivity) hη'top).1 (not_not.1 hmem)).le
  have h1 := core _ hη'pos N hdec
  have hc0 : 2 / ((2 + Real.sqrt (2 * Real.pi)) * h) ≤ η'.toReal := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hh] at h1
    linarith
  have : ENNReal.ofReal (2 / ((2 + Real.sqrt (2 * Real.pi)) * h)) ≤ η' := by
    rw [← ENNReal.ofReal_toReal hη'top]
    exact ENNReal.ofReal_le_ofReal hc0
  exact absurd hη'2 (not_lt.2 this)

/-- **`prop:grid-jet`(5)**, the closing sentence: no real square root `s` of `δᵢ²` carried by the
`i`-th axis has `|s(meᵢ)| = o(1/|m|)`. -/
theorem grid_jet_5_not_little_o {h : ℝ} (hh : 0 < h) (i : Fin d) (s : Zd d → ℝ)
    (hs : IsAxisCarried i s) (hss : kconv s s = secondDiffKernel h i) :
    ¬ (fun m : ℤ => s (m • zbasis i)) =o[cofinite] (fun m : ℤ => 1 / |(m : ℝ)|) := by
  intro ho
  have ht : Tendsto (fun m : ℤ => |(m : ℝ)| * |s (m • zbasis i)|) cofinite (𝓝 0) := by
    have h1 := ho.tendsto_div_nhds_zero.abs
    rw [abs_zero] at h1
    refine h1.congr fun m => ?_
    rw [div_div_eq_mul_div, div_one, abs_mul, abs_abs, mul_comm]
  have hs2 : Summable fun m : ℤ => s (m • zbasis i) ^ 2 := by
    refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.2 one_lt_two) ?_
    filter_upwards [ho.bound one_pos] with m hm
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_one, abs_abs] at hm
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    calc |s (m • zbasis i)| ^ 2 ≤ (1 / |(m : ℝ)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hm 2
      _ = 1 / (m : ℝ) ^ 2 := by rw [div_pow, one_pow, sq_abs]
  have h5 := grid_jet_5 hh i s hs hs2 hss
  rw [(ENNReal.tendsto_ofReal ht).limsup_eq, ENNReal.ofReal_zero, nonpos_iff_eq_zero,
    ENNReal.ofReal_eq_zero] at h5
  have : 0 < 2 / ((2 + Real.sqrt (2 * Real.pi)) * h) := by positivity
  linarith

end Pyramids
