/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.SubsamplingLine

/-!
# The powers of the discrete Helmholtz kernel on the line

Blueprint: `blueprint/src/parts/06-helmholtz.tex`, `prop:helmholtz-subsampling`, Step 1. Wave 2,
group L, Q-0281. On `hℤ` the kernel `κ_t = ((1-a)/(1+a))a^{|n|}` factors as `(1-a)² g * g̃`, with
`g(n) = aⁿ 1_{n ≥ 0}` and `g̃(n) = g(-n)`, so
`κ_t^{*(j+1)} = (1-a)^{2(j+1)} g^{*(j+1)} * g̃^{*(j+1)}`
and `g^{*(j+1)}(n) = C(n+j, j) aⁿ 1_{n ≥ 0}` (the hockey stick). For `N ≥ 0` this gives
`κ_t^{*(j+1)}(N) = (1-a)^{2(j+1)} a^N ∑_k C(N+k+j, j) C(k+j, j) a^{2k}`, and Vandermonde's identity
writes the sum as `∑_{i ≤ j} C(N, i) w_i(a²)`, a polynomial in `N` (`linePoly`) with positive
weights `w_i`. Its two leading coefficients are computed from `w_j(x) = (1-x)^{-(j+1)}` and
`w_{j-1}(x) = j(1-x)^{-(j+1)} + (j+1)x(1-x)^{-(j+2)}`.
-/

namespace Pyramids

open AffineHemigroup

open MeasureTheory Set Filter Finset
open scoped Topology

/-! ## Sums over `ℤ` and kernels on `ℤ¹` -/

/-- A sum over `ℤ` of a sequence supported in `[0, N]`. Mathlib types only. -/
theorem tsum_int_eq_sum_range {F : ℤ → ℝ} (N : ℕ) (hF : ∀ z : ℤ, (z < 0 ∨ (N : ℤ) < z) → F z = 0) :
    ∑' z, F z = ∑ i ∈ range (N + 1), F i := by
  rw [tsum_eq_sum (s := (range (N + 1)).map Nat.castEmbedding), Finset.sum_map]
  · rfl
  · intro z hz
    apply hF
    by_contra hc
    push Not at hc
    apply hz
    rw [Finset.mem_map]
    refine ⟨z.toNat, Finset.mem_range.2 (by omega), ?_⟩
    simp only [Nat.castEmbedding_apply]
    omega

/-- A sum over `ℤ` of a sequence supported in `[N, ∞)`. Mathlib types only. -/
theorem tsum_int_from {F : ℤ → ℝ} (N : ℕ) (hF : ∀ z : ℤ, z < N → F z = 0) :
    ∑' z, F z = ∑' k : ℕ, F (N + k) := by
  refine (Function.Injective.tsum_eq (g := fun k : ℕ => (N : ℤ) + k) (fun a b h => by
    simpa using h) ?_).symm
  intro z hz
  have : ¬ z < N := fun h => hz (hF z h)
  exact ⟨(z - N).toNat, by simp only; omega⟩

/-- A sequence on `ℤ`, read as a kernel on `ℤ¹`. -/
def ofZ (f : ℤ → ℝ) : Zd 1 → ℝ := fun n => f (n 0)

theorem zd1_eq (n : Zd 1) : n = fun _ => n 0 := by
  funext j; fin_cases j; rfl

theorem tsum_zd1 (F : Zd 1 → ℝ) : ∑' m, F m = ∑' z : ℤ, F (fun _ => z) := by
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq F]
  rfl

theorem summable_ofZ_iff {f : ℤ → ℝ} : Summable (ofZ f) ↔ Summable f := by
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.summable_iff]
  rfl

theorem kconv_ofZ (f g : ℤ → ℝ) (n : Zd 1) :
    kconv (ofZ f) (ofZ g) n = ∑' z, f z * g (n 0 - z) := by
  rw [kconv, tsum_zd1]
  rfl

/-! ## Scaling and reflection of convolution powers on `ℤ^d` -/

variable {d : ℕ}

theorem kpow_mul_const (c : ℝ) (f : Zd d → ℝ) :
    ∀ k, kpow (fun n => c * f n) k = fun n => c ^ k * kpow f k n
  | 0 => by funext n; simp [kpow]
  | k + 1 => by
    rw [kpow, kpow, kpow_mul_const c f k]
    funext n
    simp only [kconv]
    rw [← tsum_mul_left]
    congr 1
    funext m
    ring

theorem kconv_neg (f g : Zd d → ℝ) (n : Zd d) :
    kconv (fun m => f (-m)) (fun m => g (-m)) n = kconv f g (-n) := by
  unfold kconv
  conv_lhs => rw [← (Equiv.neg (Zd d)).tsum_eq]
  congr 1
  funext m
  simp only [Equiv.neg_apply, neg_neg]
  congr 2
  abel

theorem kpow_neg (f : Zd d → ℝ) : ∀ k, kpow (fun m => f (-m)) k = fun n => kpow f k (-n)
  | 0 => by funext n; simp [kpow, deltaZ]
  | k + 1 => by
    rw [kpow, kpow, kpow_neg f k]
    funext n
    exact kconv_neg _ _ n

/-! ## The one-sided geometric sequence and its powers -/

/-- `C(n+j, j) aⁿ 1_{n ≥ 0}`, the `(j+1)`-th convolution power of `g(n) = aⁿ 1_{n ≥ 0}`. -/
noncomputable def geomPow (a : ℝ) (j : ℕ) (n : ℤ) : ℝ :=
  if 0 ≤ n then ((n.toNat + j).choose j : ℝ) * a ^ n.toNat else 0

theorem geomPow_nat (a : ℝ) (j N : ℕ) : geomPow a j N = ((N + j).choose j : ℝ) * a ^ N := by
  simp [geomPow]

theorem geomPow_neg (a : ℝ) (j : ℕ) {z : ℤ} (hz : z < 0) : geomPow a j z = 0 := by
  simp [geomPow, not_le.2 hz]

theorem kpow_geomPow (a : ℝ) : ∀ j : ℕ, kpow (ofZ (geomPow a 0)) (j + 1) = ofZ (geomPow a j)
  | 0 => by simp only [kpow, kconv_deltaZ_left]
  | j + 1 => by
    rw [kpow, kpow_geomPow a j]
    funext n
    rw [kconv_ofZ]
    simp only [ofZ]
    rcases lt_or_ge (n 0) 0 with hn | hn
    · rw [geomPow_neg a _ hn]
      refine (tsum_congr fun z => ?_).trans tsum_zero
      rcases lt_or_ge z 0 with hz | hz
      · rw [geomPow_neg a j hz, zero_mul]
      · rw [geomPow_neg a 0 (by omega), mul_zero]
    · obtain ⟨N, hN⟩ : ∃ N : ℕ, n 0 = N := ⟨(n 0).toNat, by omega⟩
      rw [hN, tsum_int_eq_sum_range N]
      · have hterm : ∀ i ∈ range (N + 1), geomPow a j (i : ℤ) * geomPow a 0 ((N : ℤ) - i) =
            ((i + j).choose j : ℝ) * a ^ N := by
          intro i hi
          have hi' : i ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          rw [show (N : ℤ) - i = ((N - i : ℕ) : ℤ) by push_cast [hi']; ring, geomPow_nat,
            geomPow_nat]
          simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hi']
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_add_choose,
          geomPow_nat, add_assoc]
      · intro z hz
        rcases hz with hz | hz
        · rw [geomPow_neg a j hz, zero_mul]
        · rw [geomPow_neg a 0 (by omega), mul_zero]

theorem summable_geomPow_zero {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Summable (ofZ (geomPow a 0)) := by
  rw [summable_ofZ_iff, summable_int_iff_summable_nat_and_neg]
  refine ⟨(summable_geometric_of_lt_one ha0.le ha1).congr fun N => by
    rw [geomPow_nat]; simp, summable_of_ne_finset_zero (s := {0}) fun N hN => ?_⟩
  have : N ≠ 0 := by simpa using hN
  exact geomPow_neg a 0 (by omega)

/-- For a sequence `P` supported in `ℕ`, `(P * P̃)(N) = ∑_k P(N+k)P(k)` at `N ≥ 0`. -/
theorem kconv_refl_nat (P : ℤ → ℝ) (hP : ∀ z : ℤ, z < 0 → P z = 0) (N : ℕ) :
    kconv (ofZ P) (fun m => ofZ P (-m)) (fun _ => (N : ℤ)) = ∑' k : ℕ, P (N + k) * P k := by
  change kconv (ofZ P) (ofZ fun z => P (-z)) _ = _
  rw [kconv_ofZ, tsum_int_from N]
  · refine tsum_congr fun k => ?_
    congr 2
    ring
  · intro z hz
    rcases lt_or_ge z 0 with h0 | h0
    · rw [hP z h0, zero_mul]
    · rw [hP (-((N : ℤ) - z)) (by omega), mul_zero]

/-- **The factorization** `κ_t = (1-a)² g * g̃` on `hℤ`. -/
theorem kappa_line_factor {h t a : ℝ} (hh : 0 < h) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a + a⁻¹ = 2 + h ^ 2 / t ^ 2) :
    discreteHelmholtz 1 h t =
      fun n => (1 - a) ^ 2 * kconv (ofZ (geomPow a 0)) (fun m => ofZ (geomPow a 0) (-m)) n := by
  have hP : ∀ z : ℤ, z < 0 → geomPow a 0 z = 0 := fun z hz => geomPow_neg a 0 hz
  have hgeo : ∀ N : ℕ, kconv (ofZ (geomPow a 0)) (fun m => ofZ (geomPow a 0) (-m))
      (fun _ => (N : ℤ)) = a ^ N / (1 - a ^ 2) := by
    intro N
    rw [kconv_refl_nat _ hP N]
    have : ∀ k : ℕ, geomPow a 0 ((N : ℤ) + k) * geomPow a 0 k = a ^ N * (a ^ 2) ^ k := by
      intro k
      rw [show (N : ℤ) + k = ((N + k : ℕ) : ℤ) by push_cast; ring, geomPow_nat, geomPow_nat]
      simp only [add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul]
      ring
    rw [tsum_congr this, tsum_mul_left, tsum_geometric_of_lt_one (by positivity)
      (by nlinarith), div_eq_mul_inv]
  funext n
  have hk := line_kappa_eq hh ht ha0 ha1 hab (n 0)
  rw [← zd1_eq n] at hk
  rw [hk, geomKernel]
  have h1a : 1 - a ^ 2 ≠ 0 := by nlinarith
  have h1 : 1 + a ≠ 0 := by linarith
  rcases le_or_gt 0 (n 0) with hn | hn
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, n 0 = N := ⟨(n 0).toNat, by omega⟩
    rw [zd1_eq n, hN, hgeo N, Int.natAbs_natCast]
    field_simp
    ring
  · obtain ⟨N, hN⟩ : ∃ N : ℕ, n 0 = -(N : ℤ) := ⟨(-(n 0)).toNat, by omega⟩
    set F := ofZ (geomPow a 0) with hF
    have hsymm : kconv F (fun m => F (-m)) n = kconv F (fun m => F (-m)) (-n) := by
      have h := kconv_neg (fun m => F (-m)) F n
      have e : (fun m : Zd 1 => (fun m => F (-m)) (-m)) = F := by funext m; simp
      rw [e] at h
      rw [h, kconv_comm]
    have hn' : -n = fun _ => (N : ℤ) := by
      funext j
      rw [Subsingleton.elim j 0, Pi.neg_apply, hN, neg_neg]
    rw [hsymm, hn', hgeo N, hN, Int.natAbs_neg, Int.natAbs_natCast]
    field_simp
    ring

/-! ## The Vandermonde weights and the polynomial -/

/-- The weights `w_i(x) = ∑_k C(k+j, j-i) C(k+j, j) xᵏ` of `prop:helmholtz-subsampling`, Step 1. -/
noncomputable def lineWeight (j : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  ∑' k : ℕ, ((k + j).choose (j - i) : ℝ) * ((k + j).choose j : ℝ) * x ^ k

/-- **`P_j(x)`**, the polynomial `N ↦ ∑_{i ≤ j} C(N, i) w_i(x)`. -/
noncomputable def linePoly (j : ℕ) (x : ℝ) : Polynomial ℝ :=
  ∑ i ∈ range (j + 1), Polynomial.C (lineWeight j x i / (i.factorial : ℝ)) * descPochhammer ℝ i

theorem linePoly_eval (j : ℕ) (x : ℝ) (N : ℕ) :
    (linePoly j x).eval (N : ℝ) = ∑ i ∈ range (j + 1), (N.choose i : ℝ) * lineWeight j x i := by
  simp only [linePoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.cast_choose_eq_descPochhammer_div]
  ring

/-- `(k+M)^D xᵏ` is summable for `0 < x < 1`. Mathlib types only. -/
theorem summable_poly_geom {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (D M : ℕ) :
    Summable fun k : ℕ => ((k + M : ℕ) : ℝ) ^ D * x ^ k := by
  have h := (summable_nat_add_iff M).2 (summable_pow_mul_geometric_of_norm_lt_one D (r := x)
    (by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1))
  refine (h.mul_left (x ^ M)⁻¹).congr fun k => ?_
  rw [pow_add]
  field_simp

theorem choose_le_succ_pow {n r j : ℕ} (hr : r ≤ j) : (n.choose r : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ j := by
  have h1 : n.choose r ≤ (n + 1) ^ j :=
    (Nat.choose_le_pow n r).trans ((Nat.pow_le_pow_left (Nat.le_succ n) r).trans
      (Nat.pow_le_pow_right (Nat.succ_pos n) hr))
  exact_mod_cast h1

theorem summable_choose_term {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j r : ℕ) (hr : r ≤ j) :
    Summable fun k : ℕ => ((k + j).choose r : ℝ) * ((k + j).choose j : ℝ) * x ^ k := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_poly_geom hx0 hx1 (2 * j) (j + 1))
  have h1 := choose_le_succ_pow (n := k + j) hr
  have h2 := choose_le_succ_pow (n := k + j) (le_refl j)
  rw [show k + j + 1 = k + (j + 1) by ring] at h1 h2
  have hx : 0 ≤ x ^ k := by positivity
  calc ((k + j).choose r : ℝ) * ((k + j).choose j : ℝ) * x ^ k
      ≤ ((k + (j + 1) : ℕ) : ℝ) ^ j * ((k + (j + 1) : ℕ) : ℝ) ^ j * x ^ k := by gcongr
    _ = ((k + (j + 1) : ℕ) : ℝ) ^ (2 * j) * x ^ k := by ring

/-- **Vandermonde**: `∑_k C(N+k+j, j) C(k+j, j) xᵏ = P_j(x)(N)`. -/
theorem tsum_vandermonde {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j N : ℕ) :
    ∑' k : ℕ, ((N + k + j).choose j : ℝ) * ((k + j).choose j : ℝ) * x ^ k =
      (linePoly j x).eval (N : ℝ) := by
  rw [linePoly_eval]
  have hpt : ∀ k : ℕ, ((N + k + j).choose j : ℝ) * ((k + j).choose j : ℝ) * x ^ k =
      ∑ i ∈ range (j + 1), (N.choose i : ℝ) *
        (((k + j).choose (j - i) : ℝ) * ((k + j).choose j : ℝ) * x ^ k) := by
    intro k
    rw [show N + k + j = N + (k + j) by ring, Nat.add_choose_eq,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [tsum_congr hpt, Summable.tsum_finsetSum fun i hi =>
    (summable_choose_term hx0 hx1 j (j - i) (Nat.sub_le j i)).mul_left _]
  exact Finset.sum_congr rfl fun i _ => by rw [tsum_mul_left]; rfl

theorem lineWeight_nonneg {x : ℝ} (hx0 : 0 ≤ x) (j i : ℕ) : 0 ≤ lineWeight j x i :=
  tsum_nonneg fun k => by positivity

theorem one_le_lineWeight_zero {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    1 ≤ lineWeight j x 0 := by
  have hs := summable_choose_term hx0 hx1 j (j - 0) (Nat.sub_le j 0)
  have := hs.le_tsum 0 (fun k _ => by positivity)
  simpa [lineWeight] using this

theorem one_le_linePoly_eval {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j N : ℕ) :
    1 ≤ (linePoly j x).eval (N : ℝ) := by
  rw [linePoly_eval, Finset.sum_range_succ']
  have h0 := one_le_lineWeight_zero hx0 hx1 j
  have : 0 ≤ ∑ i ∈ range j, (N.choose (i + 1) : ℝ) * lineWeight j x (i + 1) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (lineWeight_nonneg hx0.le _ _)
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith

/-! ## The powers of `κ_t` on the line -/

/-- **`prop:helmholtz-subsampling`, Step 1**: for `N ≥ 0`,
`κ_t^{*(j+1)}(N) = (1-a)^{2(j+1)} a^N P_j(a²)(N)`, with `a + a⁻¹ = 2 + h²/t²`. -/
theorem lineHelmKernel_eq {h t a : ℝ} (hh : 0 < h) (ht : 0 < t) (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a + a⁻¹ = 2 + h ^ 2 / t ^ 2) (j N : ℕ) :
    lineHelmKernel h t (j + 1) N = (1 - a) ^ (2 * (j + 1)) * a ^ N *
      (linePoly j (a ^ 2)).eval (N : ℝ) := by
  have hs := summable_geomPow_zero ha0 ha1
  have hs' : Summable fun m : Zd 1 => ofZ (geomPow a 0) (-m) :=
    hs.comp_injective neg_injective
  have hP : ∀ z : ℤ, z < 0 → geomPow a j z = 0 := fun z hz => geomPow_neg a j hz
  set F := ofZ (geomPow a 0) with hF
  have e1a : helmKernel 1 h t (j + 1) =
      kpow (fun n => (1 - a) ^ 2 * kconv F (fun m => F (-m)) n) (j + 1) := by
    rw [helmKernel, kappa_line_factor hh ht ha0 ha1 hab]
  have e1b := kpow_mul_const ((1 - a) ^ 2) (kconv F (fun m => F (-m))) (j + 1)
  have e1c : kpow (kconv F (fun m => F (-m))) (j + 1) =
      kconv (ofZ (geomPow a j)) (fun m => ofZ (geomPow a j) (-m)) := by
    rw [← kpow_kconv hs hs', kpow_neg, kpow_geomPow]
  have e1 : lineHelmKernel h t (j + 1) N = ((1 - a) ^ 2) ^ (j + 1) *
      kconv (ofZ (geomPow a j)) (fun m => ofZ (geomPow a j) (-m)) (fun _ => (N : ℤ)) := by
    change helmKernel 1 h t (j + 1) (fun _ => (N : ℤ)) = _
    rw [e1a, e1b, e1c]
  rw [e1, kconv_refl_nat _ hP N, ← tsum_vandermonde (pow_pos ha0 2) (by nlinarith) j N,
    ← pow_mul, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [show (N : ℤ) + k = ((N + k : ℕ) : ℤ) by push_cast; ring, geomPow_nat, geomPow_nat]
  ring

/-! ## The two leading coefficients -/

theorem descPochhammer_coeff_self (i : ℕ) : (descPochhammer ℝ i).coeff i = 1 := by
  have := monic_descPochhammer ℝ i
  rwa [Polynomial.Monic, Polynomial.leadingCoeff, descPochhammer_natDegree] at this

theorem descPochhammer_coeff_gt {i n : ℕ} (h : i < n) : (descPochhammer ℝ i).coeff n = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [descPochhammer_natDegree]; exact h)

theorem descPochhammer_coeff_pred (l : ℕ) :
    (descPochhammer ℝ (l + 1)).coeff l = -((l : ℝ) * (l + 1) / 2) := by
  induction l with
  | zero => simp [descPochhammer_one]
  | succ l ih =>
    rw [descPochhammer_succ_right, ← Polynomial.C_eq_natCast, Polynomial.coeff_mul_X_sub_C, ih,
      descPochhammer_coeff_self]
    push_cast
    ring

theorem linePoly_coeff (j : ℕ) (x : ℝ) (n : ℕ) :
    (linePoly j x).coeff n =
      ∑ i ∈ range (j + 1), lineWeight j x i / i.factorial * (descPochhammer ℝ i).coeff n := by
  simp only [linePoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]

theorem linePoly_coeff_top (j : ℕ) (x : ℝ) :
    (linePoly j x).coeff j = lineWeight j x j / j.factorial := by
  rw [linePoly_coeff, Finset.sum_range_succ, descPochhammer_coeff_self,
    Finset.sum_eq_zero fun i hi => by
      rw [descPochhammer_coeff_gt (Finset.mem_range.1 hi), mul_zero], zero_add, mul_one]

theorem linePoly_coeff_above (j : ℕ) (x : ℝ) {n : ℕ} (h : j < n) : (linePoly j x).coeff n = 0 := by
  rw [linePoly_coeff]
  exact Finset.sum_eq_zero fun i hi => by
    rw [descPochhammer_coeff_gt (by have := Finset.mem_range.1 hi; omega), mul_zero]

theorem linePoly_coeff_next (l : ℕ) (x : ℝ) :
    (linePoly (l + 1) x).coeff l = lineWeight (l + 1) x (l + 1) / (l + 1).factorial *
      (-((l : ℝ) * (l + 1) / 2)) + lineWeight (l + 1) x l / l.factorial := by
  rw [linePoly_coeff, Finset.sum_range_succ, Finset.sum_range_succ, descPochhammer_coeff_pred,
    descPochhammer_coeff_self, Finset.sum_eq_zero fun i hi => by
      rw [descPochhammer_coeff_gt (Finset.mem_range.1 hi), mul_zero], zero_add]
  ring

theorem lineWeight_top {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    lineWeight j x j = 1 / (1 - x) ^ (j + 1) := by
  simp only [lineWeight, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul]
  exact tsum_choose_mul_geometric_of_norm_lt_one j
    (by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1)

theorem linePoly_natDegree {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (j : ℕ) :
    (linePoly j x).natDegree = j := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => linePoly_coeff_above j x hn) ?_
  rw [linePoly_coeff_top, lineWeight_top hx0 hx1]
  have : 0 < 1 - x := by linarith
  positivity

/-- `w_l(x) = (l+1)(1-x)^{-(l+2)} + (l+2)x(1-x)^{-(l+3)}` for the polynomial of index `l + 1`. -/
theorem lineWeight_next {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (l : ℕ) :
    lineWeight (l + 1) x l =
      (l + 1 : ℝ) / (1 - x) ^ (l + 2) + (l + 2 : ℝ) * x / (1 - x) ^ (l + 3) := by
  have hn : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have h1 := hasSum_choose_mul_geometric_of_norm_lt_one (l + 1) hn
  -- `∑_k C(k+l+1, l+2) xᵏ = x(1-x)^{-(l+3)}`, by the shift `k ↦ k + 1`
  have h2 : HasSum (fun k : ℕ => ((k + (l + 1)).choose (l + 2) : ℝ) * x ^ k)
      (x / (1 - x) ^ (l + 3)) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one (l + 2) hn).mul_left x
    refine (hasSum_nat_add_iff' 1).1 ?_
    change HasSum (fun n : ℕ => ((n + 1 + (l + 1)).choose (l + 2) : ℝ) * x ^ (n + 1))
      (x / (1 - x) ^ (l + 3) - ∑ i ∈ range 1, ((i + (l + 1)).choose (l + 2) : ℝ) * x ^ i)
    have e : (fun n : ℕ => ((n + 1 + (l + 1)).choose (l + 2) : ℝ) * x ^ (n + 1)) =
        fun k => x * (((k + (l + 2)).choose (l + 2) : ℝ) * x ^ k) := by
      funext k
      rw [show k + 1 + (l + 1) = k + (l + 2) by ring, pow_succ]
      ring
    have v : x / (1 - x) ^ (l + 3) - ∑ i ∈ range 1, ((i + (l + 1)).choose (l + 2) : ℝ) * x ^ i =
        x * (1 / (1 - x) ^ (l + 2 + 1)) := by
      rw [Finset.sum_range_one, zero_add, Nat.choose_eq_zero_of_lt (show l + 1 < l + 2 by omega)]
      ring
    rw [e, v]
    exact h
  have h3 := (h1.mul_left (l + 1 : ℝ)).add (h2.mul_left (l + 2 : ℝ))
  rw [lineWeight]
  convert h3.tsum_eq using 1
  · refine tsum_congr fun k => ?_
    have hc := Nat.choose_succ_right_eq (k + (l + 1)) (l + 1)
    rw [show k + (l + 1) - (l + 1) = k by omega] at hc
    have hc' : ((k + (l + 1)).choose (l + 2) : ℝ) * (l + 2 : ℝ) =
        ((k + (l + 1)).choose (l + 1) : ℝ) * k := by exact_mod_cast hc
    rw [show l + 1 - l = 1 by omega, Nat.choose_one_right, Nat.cast_add, Nat.cast_add,
      Nat.cast_one]
    linear_combination (-(x ^ k)) * hc'
  · ring

end Pyramids
