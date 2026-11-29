/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SubsamplingRatio

/-!
# `prop:helmholtz-subsampling`(3)–(4): dimension `d ≥ 2`, and the axiswise products

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:helmholtz-subsampling`. Wave 2, group L,
Q-0281.

**Clause (3), by twisted marginals.** Write `ℤ^{k+1} = ℤ × ℤ^k`. For a summable kernel `u` and
`θ ∈ ℝ^k`, the *twisted axis marginal* is `T_θu(n₁) = ∑_{n'} u(n₁, n') ∏ᵢ cos(θᵢn'ᵢ)`. Since
`φ(n' - eᵢ) + φ(n' + eᵢ) = 2cos θᵢ φ(n')` for `φ = ∏ᵢ cos(θᵢ ·)`, an identity
`(1 - t²Δ_h)v = w` on `ℤ^{k+1}` becomes `A_θ T_θv(n) - c(T_θv(n+1) + T_θv(n-1)) = T_θw(n)` on `ℤ`,
with
`c = t²/h²` and `A_θ = 1 + 2c + c∑ᵢ(2 - 2cos θᵢ)`; by induction on the index and the uniqueness of
bounded solutions, `T_θ(κ_t^{*γ})` is a multiple of a member of index `γ` of the family on the line
(`twist_helmKernel`), with the ratio `a_θ` of `a + a⁻¹ = A_θ/c`. This is the blueprint's
`(1 + cD((ze₁ + 2πr)/q))^{-γ}`, read off on the sequence side, with no Fourier series. The
characters of `(ℤ/q)^k` give `∑_{m'} u(n₁, qm') = q^{-k}∑_r T_{2πr/q}u(n₁)` (`sum_twist`), so the
coarse axis marginal of the subsample is a sum of polynomial-times-geometric sequences, one per
`r`, with the largest ratio at `r = 0` alone; the coarse member's marginal is `T_0`, one such
sequence, and Step 3 (`one_ratio`) forces the terms `r ≠ 0`, which are positive, to vanish.

**Clause (4).** Setting all coordinates but one to `0` reduces a product to its factors, and
clause (2) applies to each.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Finset
open scoped Topology Real

variable {d : ℕ}

/-! ## `(1 - t²Δ_h)κ_t^{*(γ+1)} = κ_t^{*γ}` -/

theorem helmKernel_succ_eqn (hd : 1 ≤ d) {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (γ : ℕ)
    (n : Zd d) :
    helmKernel d h t (γ + 1) n - t ^ 2 * gridLap h (helmKernel d h t (γ + 1)) n =
      helmKernel d h t γ n := by
  have hk := isProbKernel_discreteHelmholtz hd hh ht
  obtain ⟨C, hC⟩ := bounded_of_summable_Z hk.2.1
  have hs := summable_kpow hk.2.1 γ
  have ht2 : t ^ 2 ≠ 0 := by positivity
  have hL : gridLap h (discreteHelmholtz d h t) = fun m =>
      (t ^ 2)⁻¹ * discreteHelmholtz d h t m + (-(t ^ 2)⁻¹) * deltaZ m := by
    funext m
    have := discreteHelmholtz_eqn hd hh ht m
    field_simp
    linarith
  simp only [helmKernel, kpow]
  rw [gridLap_kconv h hs hC n, hL, kconv_add_smul_right hs hk.2.1 summable_deltaZ,
    kconv_deltaZ_right]
  field_simp
  ring

/-- The equation on the line: `(1+2c)L(n) - c(L(n+1) + L(n-1)) = L'(n)`, `c = t²/h²`. -/
theorem lineHelmKernel_succ_eqn {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (γ : ℕ) (n : ℤ) :
    (1 + 2 * (t ^ 2 / h ^ 2)) * lineHelmKernel h t (γ + 1) n -
        t ^ 2 / h ^ 2 * (lineHelmKernel h t (γ + 1) (n + 1) + lineHelmKernel h t (γ + 1) (n - 1)) =
      lineHelmKernel h t γ n := by
  have he := helmKernel_succ_eqn (le_refl 1) hh ht γ (fun _ => n)
  have hp : (fun _ : Fin 1 => n) + zbasis 0 = fun _ => n + 1 := by
    funext j; rw [Subsingleton.elim j 0]; simp [zbasis]
  have hm : (fun _ : Fin 1 => n) - zbasis 0 = fun _ => n - 1 := by
    funext j; rw [Subsingleton.elim j 0]; simp [zbasis]
  rw [gridLap, Fin.sum_univ_one, hp, hm] at he
  simp only [lineHelmKernel]
  rw [← he]
  field_simp
  ring

theorem summable_lineHelmKernel {h t : ℝ} (hh : 0 < h) (ht : 0 < t) (γ : ℕ) :
    Summable (lineHelmKernel h t γ) := by
  have hs := summable_kpow (isProbKernel_discreteHelmholtz (le_refl 1) hh ht).2.1 γ
  exact hs.comp_injective (fun x y hxy => by simpa using congrFun hxy 0)

theorem lineHelmKernel_zero_pos {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {γ : ℕ} (hγ : 1 ≤ γ) :
    0 < lineHelmKernel h t γ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, γ = j + 1 := ⟨γ - 1, by omega⟩
  obtain ⟨a, ha0, ha1, hab⟩ := root_of_range hh ht
  have := lineHelmKernel_eq hh ht ha0 ha1 hab j 0
  have h1 := one_le_linePoly_eval (pow_pos ha0 2) (by nlinarith) j 0
  simp only [Nat.cast_zero, pow_zero, mul_one] at this h1
  rw [this]
  exact mul_pos (pow_pos (by linarith) _) (by linarith)

/-! ## Twisted axis marginals -/

section Twist

variable {k : ℕ}

/-- `φ_θ(n') = ∏ᵢ cos(θᵢ n'ᵢ)` on `ℤ^k`. -/
noncomputable def cosWeight (θ : Fin k → ℝ) (n : Zd k) : ℝ := ∏ i, Real.cos (θ i * n i)

theorem abs_cosWeight_le (θ : Fin k → ℝ) (n : Zd k) : |cosWeight θ n| ≤ 1 := by
  rw [cosWeight, Finset.abs_prod]
  exact Finset.prod_le_one (fun i _ => abs_nonneg _) fun i _ => Real.abs_cos_le_one _

/-- **The twisted axis marginal** `T_θu(n₁) = ∑_{n'} u(n₁, n') φ_θ(n')` of a kernel on
`ℤ^{k+1} = ℤ × ℤ^k`. -/
noncomputable def twist (θ : Fin k → ℝ) (u : Zd (k + 1) → ℝ) (n₁ : ℤ) : ℝ :=
  ∑' n' : Zd k, u (Fin.cons n₁ n') * cosWeight θ n'

theorem summable_cons {u : Zd (k + 1) → ℝ} (hu : Summable u) :
    Summable fun p : ℤ × Zd k => u (Fin.cons p.1 p.2) :=
  hu.comp_injective fun _ _ hpq => Prod.ext_iff.2 (Fin.cons_injective2 hpq)

theorem summable_twist_term {u : Zd (k + 1) → ℝ} (hu : Summable u) (θ : Fin k → ℝ) :
    Summable fun p : ℤ × Zd k => u (Fin.cons p.1 p.2) * cosWeight θ p.2 := by
  refine Summable.of_norm_bounded (summable_cons hu).norm fun p => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |u (Fin.cons p.1 p.2)| * |cosWeight θ p.2| ≤ |u (Fin.cons p.1 p.2)| * 1 := by
        gcongr; exact abs_cosWeight_le θ p.2
    _ = ‖u (Fin.cons p.1 p.2)‖ := by rw [mul_one, Real.norm_eq_abs]

theorem summable_fiber_twist {u : Zd (k + 1) → ℝ} (hu : Summable u) (θ : Fin k → ℝ) (n₁ : ℤ) :
    Summable fun n' : Zd k => u (Fin.cons n₁ n') * cosWeight θ n' :=
  (summable_twist_term hu θ).prod_factor n₁

theorem summable_twist {u : Zd (k + 1) → ℝ} (hu : Summable u) (θ : Fin k → ℝ) :
    Summable (twist θ u) :=
  (summable_twist_term hu θ).prod

theorem cons_add_zbasis_zero (n₁ : ℤ) (n' : Zd k) :
    (Fin.cons n₁ n' : Zd (k + 1)) + zbasis 0 = Fin.cons (n₁ + 1) n' := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [zbasis, Fin.succ_ne_zero]

theorem cons_sub_zbasis_zero (n₁ : ℤ) (n' : Zd k) :
    (Fin.cons n₁ n' : Zd (k + 1)) - zbasis 0 = Fin.cons (n₁ - 1) n' := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [zbasis, Fin.succ_ne_zero]

theorem cons_add_zbasis_succ (n₁ : ℤ) (n' : Zd k) (j : Fin k) :
    (Fin.cons n₁ n' : Zd (k + 1)) + zbasis j.succ = Fin.cons n₁ (n' + zbasis j) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [zbasis, Pi.single_apply, (Fin.succ_ne_zero j).symm]

theorem cons_sub_zbasis_succ (n₁ : ℤ) (n' : Zd k) (j : Fin k) :
    (Fin.cons n₁ n' : Zd (k + 1)) - zbasis j.succ = Fin.cons n₁ (n' - zbasis j) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [zbasis, Pi.single_apply, (Fin.succ_ne_zero j).symm]

/-- `φ(n - eⱼ) + φ(n + eⱼ) = 2cos θⱼ φ(n)`. -/
theorem cosWeight_shift (θ : Fin k → ℝ) (n : Zd k) (j : Fin k) :
    cosWeight θ (n - zbasis j) + cosWeight θ (n + zbasis j) =
      2 * Real.cos (θ j) * cosWeight θ n := by
  simp only [cosWeight]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have hrest : ∀ v : Zd k, (∀ i, i ≠ j → v i = n i) →
      ∏ i ∈ univ.erase j, Real.cos (θ i * v i) = ∏ i ∈ univ.erase j, Real.cos (θ i * n i) :=
    fun v hv => Finset.prod_congr rfl fun i hi => by rw [hv i (Finset.ne_of_mem_erase hi)]
  rw [hrest (n - zbasis j) (fun i hi => by simp [zbasis, hi]),
    hrest (n + zbasis j) (fun i hi => by simp [zbasis, hi])]
  simp only [Pi.sub_apply, Pi.add_apply, zbasis, Pi.single_eq_same]
  push_cast
  rw [mul_sub, mul_add, mul_one, Real.cos_sub, Real.cos_add]
  ring

theorem hasSum_shift {f : Zd k → ℝ} {S : ℝ} (hf : HasSum f S) (v : Zd k) :
    HasSum (fun n => f (n + v)) S :=
  (Equiv.addRight v).hasSum_iff.2 hf

/-- **The twisted marginal of `(1 - t²Δ_h)u = w`** is
`A_θ T_θu(n) - c(T_θu(n+1) + T_θu(n-1)) = T_θw(n)`. -/
theorem twist_eqn (θ : Fin k → ℝ) {h t : ℝ} {u w : Zd (k + 1) → ℝ} (hu : Summable u)
    (he : ∀ n, u n - t ^ 2 * gridLap h u n = w n) (n₁ : ℤ) :
    (1 + 2 * (t ^ 2 / h ^ 2) + t ^ 2 / h ^ 2 * ∑ j, (2 - 2 * Real.cos (θ j))) * twist θ u n₁ -
        t ^ 2 / h ^ 2 * (twist θ u (n₁ + 1) + twist θ u (n₁ - 1)) = twist θ w n₁ := by
  set c := t ^ 2 / h ^ 2 with hc
  set φ := cosWeight θ
  have H0 : HasSum (fun n' => u (Fin.cons n₁ n') * φ n') (twist θ u n₁) :=
    (summable_fiber_twist hu θ n₁).hasSum
  have Hp : HasSum (fun n' => u (Fin.cons (n₁ + 1) n') * φ n') (twist θ u (n₁ + 1)) :=
    (summable_fiber_twist hu θ (n₁ + 1)).hasSum
  have Hm : HasSum (fun n' => u (Fin.cons (n₁ - 1) n') * φ n') (twist θ u (n₁ - 1)) :=
    (summable_fiber_twist hu θ (n₁ - 1)).hasSum
  have hfib := (summable_cons hu).prod_factor n₁
  have hbd : ∀ (v : Zd k → ℝ), (∀ n, |v n| ≤ 1) →
      Summable fun n' : Zd k => u (Fin.cons n₁ n') * v n' := fun v hv =>
    Summable.of_norm_bounded hfib.norm fun n' => by
      simp only [norm_mul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hv n')
  have Hj : ∀ j : Fin k, HasSum (fun n' => (u (Fin.cons n₁ (n' + zbasis j)) +
      u (Fin.cons n₁ (n' - zbasis j))) * φ n') (2 * Real.cos (θ j) * twist θ u n₁) := by
    intro j
    have A1 := (hbd (fun m => φ (m - zbasis j)) fun m => abs_cosWeight_le θ _).hasSum
    have A2 := (hbd (fun m => φ (m + zbasis j)) fun m => abs_cosWeight_le θ _).hasSum
    have hsum : HasSum (fun m => u (Fin.cons n₁ m) * φ (m - zbasis j) +
        u (Fin.cons n₁ m) * φ (m + zbasis j)) (2 * Real.cos (θ j) * twist θ u n₁) := by
      refine (H0.mul_left (2 * Real.cos (θ j))).congr_fun fun m => ?_
      simp only [φ]
      rw [← mul_add, cosWeight_shift]
      ring
    have hval := (A1.add A2).unique hsum
    have B1 := hasSum_shift A1 (zbasis j)
    have B2 := hasSum_shift A2 (-zbasis j)
    rw [← hval]
    refine (B1.add B2).congr_fun fun n' => ?_
    simp only [add_sub_cancel_right, ← sub_eq_add_neg, sub_add_cancel]
    ring
  have hsum := ((H0.mul_left (1 + 2 * c + 2 * c * k)).sub ((Hp.add Hm).mul_left c)).sub
    ((hasSum_sum (s := Finset.univ) fun j _ => Hj j).mul_left c)
  have ht2 : t ^ 2 * (h ^ 2)⁻¹ = c := by rw [hc, div_eq_mul_inv]
  have hw : HasSum (fun n' => w (Fin.cons n₁ n') * φ n')
      ((1 + 2 * c + 2 * c * k) * twist θ u n₁ - c * (twist θ u (n₁ + 1) + twist θ u (n₁ - 1)) -
        c * ∑ j, 2 * Real.cos (θ j) * twist θ u n₁) := by
    refine hsum.congr_fun fun n' => ?_
    have e : w (Fin.cons n₁ n') = u (Fin.cons n₁ n') - c *
        ((u (Fin.cons (n₁ + 1) n') - 2 * u (Fin.cons n₁ n') + u (Fin.cons (n₁ - 1) n')) +
          ∑ j : Fin k, (u (Fin.cons n₁ (n' + zbasis j)) - 2 * u (Fin.cons n₁ n') +
            u (Fin.cons n₁ (n' - zbasis j)))) := by
      rw [← he, gridLap, Fin.sum_univ_succ, cons_add_zbasis_zero, cons_sub_zbasis_zero]
      simp only [cons_add_zbasis_succ, cons_sub_zbasis_succ]
      rw [← mul_assoc, ht2]
    have hs : ∑ j : Fin k, (u (Fin.cons n₁ (n' + zbasis j)) - 2 * u (Fin.cons n₁ n') +
        u (Fin.cons n₁ (n' - zbasis j))) = ∑ j : Fin k, (u (Fin.cons n₁ (n' + zbasis j)) +
          u (Fin.cons n₁ (n' - zbasis j))) - 2 * k * u (Fin.cons n₁ n') := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [e, hs, ← Finset.sum_mul]
    ring
  change _ = ∑' n', w (Fin.cons n₁ n') * φ n'
  rw [hw.tsum_eq]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul]
  ring

theorem cons_zero_zero' : (Fin.cons 0 0 : Zd (k + 1)) = 0 := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem twist_deltaZ (θ : Fin k → ℝ) (n₁ : ℤ) :
    twist θ deltaZ n₁ = if n₁ = 0 then 1 else 0 := by
  unfold twist
  split_ifs with hn
  · subst hn
    rw [tsum_eq_single 0]
    · simp [deltaZ, cosWeight, cons_zero_zero']
    · intro n' hn'
      have : (Fin.cons 0 n' : Zd (k + 1)) ≠ 0 := fun h =>
        hn' (funext fun i => by simpa using congrFun h i.succ)
      simp [deltaZ, this]
  · refine (tsum_congr fun n' => ?_).trans tsum_zero
    have : (Fin.cons n₁ n' : Zd (k + 1)) ≠ 0 := fun h => hn (by simpa using congrFun h 0)
    simp [deltaZ, this]

/-- **Each twisted marginal of `κ_t^{*γ}` on `ℤ^{k+1}` is a multiple of the member of index `γ` of
the family on a line**, the line whose ratio `a` has `a + a⁻¹ = A_θ/c`: if
`A_θ = c(2 + h₁²/t₁²)`, then `T_θ(κ_t^{*γ}) = (c₁/c)^γ λ^{(h₁,γ)}_{t₁}`, `c₁ = t₁²/h₁²`. -/
theorem twist_helmKernel (θ : Fin k → ℝ) {h t h₁ t₁ : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hh₁ : 0 < h₁) (ht₁ : 0 < t₁)
    (hA : 1 + 2 * (t ^ 2 / h ^ 2) + t ^ 2 / h ^ 2 * ∑ j, (2 - 2 * Real.cos (θ j)) =
      t ^ 2 / h ^ 2 * (2 + h₁ ^ 2 / t₁ ^ 2)) :
    ∀ (γ : ℕ) (n : ℤ), twist θ (helmKernel (k + 1) h t γ) n =
      (t₁ ^ 2 / h₁ ^ 2 / (t ^ 2 / h ^ 2)) ^ γ * lineHelmKernel h₁ t₁ γ n := by
  intro γ
  induction γ with
  | zero =>
    intro n
    have hiff : ((fun _ : Fin 1 => n) = 0) ↔ n = 0 :=
      ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
    rw [pow_zero, one_mul, helmKernel, kpow, twist_deltaZ, lineHelmKernel, helmKernel, kpow,
      deltaZ]
    simp only [hiff]
  | succ γ ih =>
    have hsu : Summable (helmKernel (k + 1) h t (γ + 1)) :=
      summable_kpow (isProbKernel_discreteHelmholtz (by omega) hh ht).2.1 _
    have hT := fun n => twist_eqn θ hsu (helmKernel_succ_eqn (by omega) hh ht γ) n
    have hL := lineHelmKernel_succ_eqn hh₁ ht₁ γ
    obtain ⟨a, ha0, ha1, hab⟩ := root_of_range hh₁ ht₁
    set c := t ^ 2 / h ^ 2 with hc
    set c₁ := t₁ ^ 2 / h₁ ^ 2 with hc₁
    set B := 2 + h₁ ^ 2 / t₁ ^ 2 with hB
    have hc0 : 0 < c := by positivity
    have hBc : B * c₁ = 1 + 2 * c₁ := by
      rw [hB, hc₁]
      field_simp
      ring
    set ρ := (c₁ / c) ^ γ / c with hρ
    have hr : (c₁ / c) ^ (γ + 1) = ρ * c₁ := by rw [hρ]; ring
    set e : ℤ → ℝ := fun n => twist θ (helmKernel (k + 1) h t (γ + 1)) n -
      (c₁ / c) ^ (γ + 1) * lineHelmKernel h₁ t₁ (γ + 1) n with he
    have hb : ∃ C, ∀ n, |e n| ≤ C := bounded_of_summable ((summable_twist hsu θ).sub
      ((summable_lineHelmKernel hh₁ ht₁ _).mul_left _))
    have hrec : ∀ n, e (n + 1) + e (n - 1) = (a + a⁻¹) * e n := by
      intro n
      have h1 := hT n
      rw [ih n, hA] at h1
      have h1' : B * twist θ (helmKernel (k + 1) h t (γ + 1)) n -
          (twist θ (helmKernel (k + 1) h t (γ + 1)) (n + 1) +
            twist θ (helmKernel (k + 1) h t (γ + 1)) (n - 1)) =
          ρ * lineHelmKernel h₁ t₁ γ n := by
        rw [hρ, div_mul_eq_mul_div, eq_div_iff hc0.ne']
        linear_combination h1
      have h2 := hL n
      simp only [he]
      rw [hab, hr]
      linear_combination (-1 : ℝ) * h1' + ρ * h2 +
        (ρ * lineHelmKernel h₁ t₁ (γ + 1) n) * hBc
    have hz := helm_homog_zero ha0 ha1 hb hrec
    intro n
    have := congrFun hz n
    simp only [he, Pi.zero_apply] at this
    linarith

/-! ### The characters of `(ℤ/q)^k` -/

theorem sum_cos_roots {q : ℕ} (hq : 0 < q) (n : ℤ) :
    ∑ r : Fin q, Real.cos (2 * π * (r : ℕ) / q * n) = if (q : ℤ) ∣ n then (q : ℝ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  split_ifs with hd
  · obtain ⟨m, rfl⟩ := hd
    have : ∀ r : Fin q, Real.cos (2 * π * (r : ℕ) / q * ((q * m : ℤ) : ℝ)) = 1 := by
      intro r
      rw [show 2 * π * (r : ℕ) / q * ((q * m : ℤ) : ℝ) = (((r : ℕ) * m : ℤ) : ℝ) * (2 * π) by
        push_cast; field_simp]
      exact Real.cos_int_mul_two_pi _
    rw [Finset.sum_congr rfl fun r _ => this r, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · set z : ℂ := Complex.exp (2 * π * n / q * Complex.I) with hzdef
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    have hz1 : z ≠ 1 := by
      intro h
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h
      apply hd
      refine ⟨m, ?_⟩
      have hpi : (2 * π * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have : (n : ℂ) = q * m := by
        apply mul_left_cancel₀ hpi
        have := hm
        field_simp at this
        linear_combination (2 * (π : ℂ) * Complex.I) * this
      exact_mod_cast this
    have hzq : z ^ q = 1 := by
      rw [hzdef, ← Complex.exp_nat_mul]
      have : (q : ℂ) * (2 * π * n / q * Complex.I) = n * (2 * π * Complex.I) := by
        field_simp
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    have hsum : ∑ r ∈ range q, z ^ r = 0 := by rw [geom_sum_eq hz1, hzq, sub_self, zero_div]
    have hre : ∀ r : ℕ, Real.cos (2 * π * r / q * n) = (z ^ r).re := by
      intro r
      rw [hzdef, ← Complex.exp_nat_mul,
        show (r : ℂ) * (2 * π * n / q * Complex.I) = ((2 * π * r / q * n : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [Fin.sum_univ_eq_sum_range (fun r => Real.cos (2 * π * r / q * n)) q]
    simp_rw [hre]
    rw [← Complex.re_sum, hsum, Complex.zero_re]

theorem sum_cosWeight_roots {q : ℕ} (hq : 0 < q) (n : Zd k) :
    ∑ r : Fin k → Fin q, cosWeight (fun i => 2 * π * (r i : ℕ) / q) n =
      if ∀ i, (q : ℤ) ∣ n i then (q : ℝ) ^ k else 0 := by
  simp only [cosWeight]
  rw [← Fintype.prod_sum (fun i (s : Fin q) => Real.cos (2 * π * (s : ℕ) / q * n i))]
  simp only [sum_cos_roots hq]
  split_ifs with h
  · rw [Finset.prod_congr rfl fun i _ => if_pos (h i), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- **The sublattice sum by characters**: `∑_r T_{2πr/q}u(n₁) = q^k ∑_{m'} u(n₁, qm')`. -/
theorem sum_twist {q : ℕ} (hq : 0 < q) {u : Zd (k + 1) → ℝ} (hu : Summable u) (n₁ : ℤ) :
    ∑ r : Fin k → Fin q, twist (fun i => 2 * π * (r i : ℕ) / q) u n₁ =
      (q : ℝ) ^ k * ∑' m : Zd k, u (Fin.cons n₁ ((q : ℤ) • m)) := by
  unfold twist
  rw [← Summable.tsum_finsetSum fun r _ => summable_fiber_twist hu _ n₁]
  simp_rw [← Finset.mul_sum, sum_cosWeight_roots hq]
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hinj : Function.Injective fun m : Zd k => (q : ℤ) • m := fun m m' hmm =>
    funext fun i => mul_left_cancel₀ hq' (by simpa using congrFun hmm i)
  have hsupp : Function.support (fun n' : Zd k => u (Fin.cons n₁ n') *
      if ∀ i, (q : ℤ) ∣ n' i then (q : ℝ) ^ k else 0) ⊆ Set.range fun m : Zd k => (q : ℤ) • m := by
    intro n' hn'
    have hd : ∀ i, (q : ℤ) ∣ n' i := by
      by_contra hc
      exact hn' (by simp only; rw [if_neg hc, mul_zero])
    exact ⟨fun i => n' i / q, funext fun i => by simp [Int.mul_ediv_cancel' (hd i)]⟩
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [if_pos fun i => ⟨m i, by simp⟩]
  ring

end Twist

/-! ## Clause (3) -/

theorem cons_smul {k : ℕ} (q M : ℤ) (m : Zd k) :
    q • (Fin.cons M m : Zd (k + 1)) = Fin.cons (q * M) (q • m) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- `a + a⁻¹` is strictly decreasing on `(0, 1)`. Mathlib types only. -/
theorem lt_of_add_inv_lt {a b : ℝ} (ha0 : 0 < a) (hb0 : 0 < b) (ha1 : a < 1) (hb1 : b < 1)
    (h : a + a⁻¹ < b + b⁻¹) : b < a := by
  by_contra hab
  push Not at hab
  have e : a + a⁻¹ - (b + b⁻¹) = (b - a) * (1 - a * b) / (a * b) := by
    field_simp
    ring
  have : 0 ≤ a + a⁻¹ - (b + b⁻¹) := by
    rw [e]
    apply div_nonneg _ (by positivity)
    exact mul_nonneg (by linarith) (by nlinarith)
  linarith

theorem cos_root_lt_one {q s : ℕ} (hs0 : 0 < s) (hsq : s < q) : Real.cos (2 * π * s / q) < 1 := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hs0.trans hsq
  have hs : (0 : ℝ) < s := by exact_mod_cast hs0
  have hsq' : (s : ℝ) < q := by exact_mod_cast hsq
  have hx0 : 0 < 2 * π * s / q := by positivity
  have hx1 : 2 * π * s / q < 2 * π := by
    rw [div_lt_iff₀ hq]
    nlinarith [Real.pi_pos]
  refine lt_of_le_of_ne (Real.cos_le_one _) fun h => ?_
  have := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hx1).1 h
  linarith

/-- **`prop:helmholtz-subsampling`(3)**, dimension `d ≥ 2`: the subsample is not exact, for any
`t > 0` and any `γ ≥ 1`. -/
theorem subsampling_not_exact (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q) {γ : ℕ}
    (hγ : 1 ≤ γ) {t : ℝ} (ht : 0 < t) : ¬ IsExactSubsample d h q t γ := by
  rintro ⟨C, hC, t', ht', γ', hγ', hex⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, γ = j + 1 := ⟨γ - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', γ' = j' + 1 := ⟨γ' - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hq0 : 0 < q := by omega
  haveI : NeZero q := ⟨by omega⟩
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hqh : 0 < (q : ℝ) * h := by positivity
  -- the fine kernel and its twisted marginals, one line per transverse residue `r`
  have hu : Summable (helmKernel (k + 1) h t (j + 1)) :=
    summable_kpow (isProbKernel_discreteHelmholtz (by omega) hh ht).2.1 _
  have hsub := fun M : ℕ => sum_twist hq0 hu ((q : ℤ) * M)
  have hcoarseT := twist_helmKernel (fun _ : Fin k => (0 : ℝ)) hqh ht' hqh ht' (by
    simp only [Real.cos_zero, mul_one, sub_self, Finset.sum_const_zero, mul_zero,
      add_zero]
    field_simp
    ring) (j' + 1)
  set c := t ^ 2 / h ^ 2 with hc
  have hc0 : 0 < c := by positivity
  set θ : (Fin k → Fin q) → Fin k → ℝ := fun r i => 2 * π * (r i : ℕ) / q with hθ
  set S : (Fin k → Fin q) → ℝ := fun r => ∑ i, (2 - 2 * Real.cos (θ r i)) with hS
  have hS0 : ∀ r, 0 ≤ S r := fun r =>
    Finset.sum_nonneg fun i _ => by linarith [Real.cos_le_one (θ r i)]
  have hSpos : ∀ r, r ≠ 0 → 0 < S r := by
    intro r hr
    obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hr (funext hcon)
    have hi' : 0 < (r i : ℕ) := Nat.pos_of_ne_zero fun h0 => hi (Fin.ext h0)
    have hlt : Real.cos (θ r i) < 1 := cos_root_lt_one hi' (r i).2
    exact Finset.sum_pos' (fun i _ => by linarith [Real.cos_le_one (θ r i)])
      ⟨i, Finset.mem_univ _, by linarith⟩
  have hSzero : S 0 = 0 := by simp [hS, hθ]
  set t₁ : (Fin k → Fin q) → ℝ := fun r => Real.sqrt (c / (1 + c * S r)) with ht₁
  have hpos1 : ∀ r, 0 < 1 + c * S r := fun r => by have := hS0 r; positivity
  have ht₁0 : ∀ r, 0 < t₁ r := fun r => Real.sqrt_pos.2 (div_pos hc0 (hpos1 r))
  have ht₁sq : ∀ r, t₁ r ^ 2 = c / (1 + c * S r) := fun r =>
    Real.sq_sqrt (div_pos hc0 (hpos1 r)).le
  have hA : ∀ r, 1 + 2 * c + c * S r = c * (2 + 1 ^ 2 / t₁ r ^ 2) := by
    intro r
    rw [ht₁sq]
    field_simp
    ring
  choose a ha0 ha1 hab using fun r => root_of_range one_pos (ht₁0 r)
  have hab' : ∀ r, a r + (a r)⁻¹ = (1 + c * S r) / c + 2 := by
    intro r
    rw [hab, ht₁sq]
    field_simp
    ring
  have hlt : ∀ r, r ≠ 0 → a r < a 0 := by
    intro r hr
    refine lt_of_add_inv_lt (ha0 0) (ha0 r) (ha1 0) (ha1 r) ?_
    rw [hab', hab', hSzero]
    have := hSpos r hr
    have : (1 + c * 0) / c < (1 + c * S r) / c := div_lt_div_of_pos_right (by nlinarith) hc0
    linarith
  set w : (Fin k → Fin q) → ℝ := fun r => (t₁ r ^ 2 / 1 ^ 2 / c) ^ (j + 1) *
    (1 - a r) ^ (2 * (j + 1)) with hw
  have hw0 : ∀ r, 0 < w r := fun r => by
    have := ht₁0 r
    have : 0 < 1 - a r := by linarith [ha1 r]
    positivity
  have htw : ∀ r (N : ℕ), twist (θ r) (helmKernel (k + 1) h t (j + 1)) N =
      w r * a r ^ N * (linePoly j (a r ^ 2)).eval (N : ℝ) := by
    intro r N
    rw [twist_helmKernel (θ r) hh ht one_pos (ht₁0 r) (hA r) (j + 1) N,
      lineHelmKernel_eq one_pos (ht₁0 r) (ha0 r) (ha1 r) (hab r)]
    simp only [hw]
    ring
  -- the coarse member
  obtain ⟨a', ha0', ha1', hab''⟩ := root_of_range hqh ht'
  set K' := (1 - a') ^ (2 * (j' + 1)) with hK'
  have hK0' : 0 < K' := pow_pos (by linarith) _
  -- the marginals agree
  have hmarg : ∀ M : ℕ, ∑ r, w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) =
      (q : ℝ) ^ k * C * K' * a' ^ M * (linePoly j' (a' ^ 2)).eval (M : ℝ) := by
    intro M
    have h1 := hsub M
    have h2 : ∑' m : Zd k, helmKernel (k + 1) h t (j + 1) (Fin.cons ((q : ℤ) * M) ((q : ℤ) • m)) =
        C * ∑' m : Zd k, helmKernel (k + 1) (q * h) t' (j' + 1) (Fin.cons (M : ℤ) m) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun m => ?_
      rw [← cons_smul]
      exact hex _
    have h3 : ∑' m : Zd k, helmKernel (k + 1) (q * h) t' (j' + 1) (Fin.cons (M : ℤ) m) =
        lineHelmKernel (q * h) t' (j' + 1) M := by
      have := hcoarseT M
      rw [div_self (by positivity), one_pow, one_mul] at this
      rw [← this]
      simp [twist, cosWeight]
    rw [h2, h3, lineHelmKernel_eq hqh ht' ha0' ha1' hab''] at h1
    have e : ∀ r, twist (fun i => 2 * π * ((r i : ℕ) : ℝ) / q) (helmKernel (k + 1) h t (j + 1))
        ((q : ℤ) * M) = w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) := by
      intro r
      rw [show ((q : ℤ) * M) = ((q * M : ℕ) : ℤ) by push_cast; ring]
      exact htw r (q * M)
    rw [Finset.sum_congr rfl fun r _ => e r] at h1
    rw [h1]
    ring
  -- Step 3 with the residue `r = 0` against the coarse member, the others as the error
  set x := a 0 ^ q with hx
  have hx0 : 0 < x := pow_pos (ha0 0) q
  set p : Polynomial ℝ := Polynomial.C (w 0) *
    (linePoly j (a 0 ^ 2)).comp (Polynomial.C (q : ℝ) * Polynomial.X) with hp
  set p' : Polynomial ℝ := Polynomial.C ((q : ℝ) ^ k * C * K') * linePoly j' (a' ^ 2) with hp'
  set E : ℕ → ℝ := fun M => ∑ r ∈ univ.erase 0,
    w r * a r ^ (q * M) * (linePoly j (a r ^ 2)).eval ((q * M : ℕ) : ℝ) with hE
  have hpe : ∀ M : ℕ, p.eval (M : ℝ) = w 0 * (linePoly j (a 0 ^ 2)).eval ((q * M : ℕ) : ℝ) := by
    intro M
    simp [hp, Polynomial.eval_comp]
  have hpe' : ∀ M : ℕ, p'.eval (M : ℝ) = (q : ℝ) ^ k * C * K' * (linePoly j' (a' ^ 2)).eval
      (M : ℝ) := by
    intro M
    simp [hp']
  have hroots : ∀ r, 0 < a r ^ 2 ∧ a r ^ 2 < 1 := fun r =>
    ⟨pow_pos (ha0 r) 2, by nlinarith [ha0 r, ha1 r]⟩
  have hroot' : 0 < a' ^ 2 ∧ a' ^ 2 < 1 := ⟨pow_pos ha0' 2, by nlinarith⟩
  have key : ∀ M : ℕ, p.eval (M : ℝ) * x ^ M + E M = p'.eval (M : ℝ) * a' ^ M := by
    intro M
    rw [hpe, hpe', hx, ← pow_mul, hE]
    simp only
    have h := hmarg M
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)] at h
    linear_combination h
  have hδ1 : ∀ M : ℕ, min (w 0) ((q : ℝ) ^ k * C * K') ≤ p.eval (M : ℝ) := fun M => by
    rw [hpe]
    have := one_le_linePoly_eval (hroots 0).1 (hroots 0).2 j (q * M)
    exact (min_le_left _ _).trans (by nlinarith [hw0 0])
  have hqk : 0 < (q : ℝ) ^ k * C * K' := by positivity
  have hδ2 : ∀ M : ℕ, min (w 0) ((q : ℝ) ^ k * C * K') ≤ p'.eval (M : ℝ) := fun M => by
    rw [hpe']
    have := one_le_linePoly_eval hroot'.1 hroot'.2 j' M
    exact (min_le_right _ _).trans (by nlinarith)
  have hEt : Tendsto (fun M => E M / x ^ M) atTop (𝓝 0) := by
    have hterm : ∀ r ∈ univ.erase (0 : Fin k → Fin q), Tendsto (fun M : ℕ => w r *
        (((linePoly j (a r ^ 2)).comp (Polynomial.C (q : ℝ) * Polynomial.X)).eval (M : ℝ) *
          ((a r / a 0) ^ q) ^ M)) atTop (𝓝 0) := by
      intro r hr
      have hr0 : r ≠ 0 := Finset.ne_of_mem_erase hr
      have hρ0 : 0 ≤ (a r / a 0) ^ q := pow_nonneg (div_nonneg (ha0 r).le (ha0 0).le) q
      have hρ1 : (a r / a 0) ^ q < 1 :=
        pow_lt_one₀ (div_nonneg (ha0 r).le (ha0 0).le) ((div_lt_one (ha0 0)).2 (hlt r hr0))
          (by omega)
      simpa only [mul_zero] using (poly_mul_geom_tendsto ((linePoly j (a r ^ 2)).comp
        (Polynomial.C (q : ℝ) * Polynomial.X)) hρ0 hρ1).const_mul (w r)
    have := tendsto_finsetSum _ hterm
    simp only [Finset.sum_const_zero] at this
    refine this.congr fun M => ?_
    rw [hE]
    simp only
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h0 : a 0 ≠ 0 := (ha0 0).ne'
    rw [hx, Polynomial.eval_comp]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← pow_mul, ← pow_mul, div_pow]
    push_cast
    field_simp
  obtain ⟨-, -, hE0⟩ := one_ratio hx0 ha0' p p' hδ1 hδ2 (lt_min (hw0 0) hqk) E hEt key
  -- but the terms `r ≠ 0` are positive
  have hpos : 0 < E 0 := by
    rw [hE]
    simp only
    have hne : (univ.erase (0 : Fin k → Fin q)).Nonempty := by
      refine ⟨fun _ => ⟨1, by omega⟩, Finset.mem_erase.2 ⟨fun h0 => ?_, Finset.mem_univ _⟩⟩
      have := congrFun h0 ⟨0, by omega⟩
      simp [Fin.ext_iff] at this
    refine Finset.sum_pos (fun r _ => ?_) hne
    have := one_le_linePoly_eval (hroots r).1 (hroots r).2 j (q * 0)
    have := hw0 r
    have := pow_pos (ha0 r) (q * 0)
    positivity
  linarith [hE0 0]

/-! ## Clause (4) -/

theorem helmKernel_one_eq (h t : ℝ) (γ : ℕ) (m : Zd 1) :
    helmKernel 1 h t γ m = lineHelmKernel h t γ (m 0) := by
  rw [lineHelmKernel, ← zd1_eq]

/-- **`prop:helmholtz-subsampling`(4)**, the axiswise products: the subsample of the product kernel
whose `i`-th factor is the member of index `γᵢ` and range `tᵢ` of the family on `hℤ` is proportional
to a product of members of the family on `qhℤ` if and only if every `γᵢ = 1`. -/
theorem subsampling_products {h : ℝ} (hh : 0 < h) {q : ℕ} (hq : 2 ≤ q)
    (t : Fin d → ℝ) (ht : ∀ i, 0 < t i) (γ : Fin d → ℕ) (hγ : ∀ i, 1 ≤ γ i) :
    (∃ C : ℝ, 0 < C ∧ ∃ t' : Fin d → ℝ, (∀ i, 0 < t' i) ∧ ∃ γ' : Fin d → ℕ, (∀ i, 1 ≤ γ' i) ∧
        ∀ m : Zd d, ∏ i, lineHelmKernel h (t i) (γ i) (q * m i) =
          C * ∏ i, lineHelmKernel (q * h) (t' i) (γ' i) (m i)) ↔
      ∀ i, γ i = 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hqh : 0 < (q : ℝ) * h := by positivity
  constructor
  · rintro ⟨C, hC, t', ht', γ', hγ', hprod⟩ i
    by_contra hi
    have hi2 : 2 ≤ γ i := by have := hγ i; omega
    apply subsampling_line_not_exact hh hq hi2 (ht i)
    set P := ∏ l ∈ univ.erase i, lineHelmKernel h (t l) (γ l) 0 with hP
    set P' := ∏ l ∈ univ.erase i, lineHelmKernel (q * h) (t' l) (γ' l) 0 with hP'
    have hP0 : 0 < P := Finset.prod_pos fun l _ => lineHelmKernel_zero_pos hh (ht l) (hγ l)
    have hP0' : 0 < P' := Finset.prod_pos fun l _ => lineHelmKernel_zero_pos hqh (ht' l) (hγ' l)
    refine ⟨C * P' / P, by positivity, t' i, ht' i, γ' i, hγ' i, fun m => ?_⟩
    have h1 := hprod (Pi.single i (m 0))
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)] at h1
    have e1 : ∏ l ∈ univ.erase i, lineHelmKernel h (t l) (γ l) (q * (Pi.single i (m 0) : Zd d) l) =
        P :=
      Finset.prod_congr rfl fun l hl => by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl), mul_zero]
    have e2 : ∏ l ∈ univ.erase i, lineHelmKernel (q * h) (t' l) (γ' l)
        ((Pi.single i (m 0) : Zd d) l) =
        P' := Finset.prod_congr rfl fun l hl => by
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hl)]
    rw [e1, e2, Pi.single_eq_same] at h1
    rw [helmKernel_one_eq, helmKernel_one_eq]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination h1
  · intro h1
    choose a ha0 ha1 hab hfine t' ht' hAt' hcoarse C hC hsub using
      fun i => subsampling_line_index_one hh hq (ht i)
    refine ⟨∏ i, C i, Finset.prod_pos fun i _ => hC i, t', ht', fun _ => 1, fun _ => le_rfl,
      fun m => ?_⟩
    simp only [h1]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hsub i (m i)

end Pyramids
