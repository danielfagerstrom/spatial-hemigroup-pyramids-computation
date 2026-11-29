/-
Copyright (c) 2026 Daniel Fagerström. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSES/Apache-2.0.txt.
Authors: Daniel Fagerström
-/
import Pyramids.NoFactorization
import Pyramids.Defs.Computation
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# `cor:no-first-order-cascade`: the Helmholtz symbol is irreducible

Blueprint: `blueprint/src/parts/07-computation.tex`, `cor:no-first-order-cascade`. Phase 5, wave 1b.

A polynomial of total degree at most one is `C a₀ + ∑ᵢ C aᵢ Xᵢ` (`eq_affine_of_totalDegree_le_one`),
so its values are those of an affine function, and `no_first_order_factorization` (the function
identity on `ℝ^d`) applies to any factorization into two such polynomials. With the degree of a
product the sum of the degrees (`totalDegree_mul_of_isDomain`), this gives irreducibility: a
factor of degree `0` is a nonzero constant, a unit. The same lemma, with the second factor `1`,
shows that the symbol has total degree at least `2`. Irreducible is prime in the factorial ring
`ℂ[ω_1, …, ω_d]`, which gives (2). For the quotient, `Q := (1 + t²|ω|²)∏N_j - ∏D_j` times `∏D_j`
vanishes at every real point; Alon's combinatorial Nullstellensatz
(`MvPolynomial.eq_zero_of_eval_zero_at_prod_finset`, on grids of natural numbers) makes it the zero
polynomial, and `∏D_j ≠ 0`.
-/

namespace Pyramids

open MvPolynomial

variable {d : ℕ}

/-- A polynomial of total degree at most one is `C a₀ + ∑ᵢ C aᵢ Xᵢ`. -/
theorem eq_affine_of_totalDegree_le_one {P : MvPolynomial (Fin d) ℂ} (hP : P.totalDegree ≤ 1) :
    P = C (coeff 0 P) + ∑ i, C (coeff (Finsupp.single i 1) P) * X i := by
  classical
  ext m
  simp only [coeff_add, coeff_C, coeff_sum, coeff_C_mul, coeff_X]
  by_cases hm0 : m = 0
  · subst hm0
    simp
  rw [if_neg (Ne.symm hm0), zero_add]
  by_cases hm1 : ∃ j, m = Finsupp.single j 1
  · obtain ⟨j, rfl⟩ := hm1
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      rw [if_neg]
      · simp
      · intro h
        exact hij (Finsupp.single_left_injective one_ne_zero h)
    · simp
  · push Not at hm1
    rw [Finset.sum_eq_zero]
    · apply coeff_eq_zero_of_totalDegree_lt
      rw [← Finsupp.degree_apply, Finsupp.degree_eq_sum]
      obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
        by_contra! h
        exact hm0 (Finsupp.ext h)
      by_cases hj2 : 2 ≤ m j
      · calc P.totalDegree ≤ 1 := hP
          _ < 2 := by norm_num
          _ ≤ m j := hj2
          _ ≤ ∑ i, m i := Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_univ j)
      · have hj1 : m j = 1 := by omega
        obtain ⟨k, hk⟩ : ∃ k, m k ≠ Finsupp.single j 1 k := by
          by_contra! h
          exact hm1 j (Finsupp.ext h)
        have hkj : k ≠ j := by
          rintro rfl
          simp [hj1] at hk
        have hk0 : m k ≠ 0 := by
          simpa [Finsupp.single_apply, Ne.symm hkj] using hk
        calc P.totalDegree ≤ 1 := hP
          _ < m j + m k := by omega
          _ = ∑ i ∈ {j, k}, m i := by rw [Finset.sum_pair (Ne.symm hkj)]
          _ ≤ ∑ i, m i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun i _ _ => Nat.zero_le _)
    · intro i _
      rw [if_neg]
      · simp
      · intro h
        exact hm1 i h.symm

/-- The value of a polynomial of total degree at most one. -/
theorem eval_of_totalDegree_le_one {P : MvPolynomial (Fin d) ℂ} (hP : P.totalDegree ≤ 1)
    (x : Fin d → ℂ) :
    eval x P = coeff 0 P + ∑ i, coeff (Finsupp.single i 1) P * x i := by
  conv_lhs => rw [eq_affine_of_totalDegree_le_one hP]
  simp [map_sum]

theorem eval_helmholtzSymbolPoly (t : ℝ) (ω : Fin d → ℝ) :
    eval (fun i => (ω i : ℂ)) (helmholtzSymbolPoly d t) =
      (((1 + t ^ 2 * ∑ i, ω i ^ 2 : ℝ)) : ℂ) := by
  simp [helmholtzSymbolPoly, map_sum]

theorem totalDegree_helmholtzSymbolPoly_le (t : ℝ) : (helmholtzSymbolPoly d t).totalDegree ≤ 2 := by
  unfold helmholtzSymbolPoly
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (totalDegree_X_pow _ _).le

/-- The symbol is not of total degree at most one. -/
theorem two_le_totalDegree_helmholtzSymbolPoly (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    2 ≤ (helmholtzSymbolPoly d t).totalDegree := by
  by_contra! h
  have h1 : (helmholtzSymbolPoly d t).totalDegree ≤ 1 := by omega
  apply no_first_order_factorization hd ht
  refine ⟨coeff 0 (helmholtzSymbolPoly d t), 1,
    fun i => coeff (Finsupp.single i 1) (helmholtzSymbolPoly d t), 0, fun ω => ?_⟩
  rw [← eval_helmholtzSymbolPoly, eval_of_totalDegree_le_one h1]
  simp

theorem helmholtzSymbolPoly_ne_zero (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    helmholtzSymbolPoly d t ≠ 0 := by
  intro h
  have := two_le_totalDegree_helmholtzSymbolPoly hd ht
  rw [h, totalDegree_zero] at this
  omega

/-- A nonzero polynomial of total degree zero is a unit. -/
theorem isUnit_of_totalDegree_eq_zero {P : MvPolynomial (Fin d) ℂ} (hP : P ≠ 0)
    (h0 : P.totalDegree = 0) : IsUnit P := by
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0] at hP ⊢
  have : coeff 0 P ≠ 0 := by
    intro h; apply hP; rw [h, C_0]
  exact (isUnit_iff_ne_zero.2 this).map C

/-- **`cor:no-first-order-cascade`(1).** For `d ≥ 2` and `t > 0` the polynomial `1 + t²|ω|²` is
irreducible in `ℂ[ω_1, …, ω_d]`. -/
theorem no_first_order_cascade_1 {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    Irreducible (helmholtzSymbolPoly d t) := by
  have hp0 := helmholtzSymbolPoly_ne_zero hd ht
  have hdeg2 := two_le_totalDegree_helmholtzSymbolPoly hd ht
  have hdegle := totalDegree_helmholtzSymbolPoly_le (d := d) t
  rw [irreducible_iff]
  constructor
  · intro hu
    rw [isUnit_iff_eq_C_of_isReduced] at hu
    obtain ⟨r, _, hr⟩ := hu
    rw [hr, totalDegree_C] at hdeg2
    omega
  · intro a b hab
    have ha : a ≠ 0 := by rintro rfl; rw [zero_mul] at hab; exact hp0 hab
    have hb : b ≠ 0 := by rintro rfl; rw [mul_zero] at hab; exact hp0 hab
    have hsum := totalDegree_mul_of_isDomain ha hb
    rw [← hab] at hsum
    by_cases ha0 : a.totalDegree = 0
    · exact Or.inl (isUnit_of_totalDegree_eq_zero ha ha0)
    by_cases hb0 : b.totalDegree = 0
    · exact Or.inr (isUnit_of_totalDegree_eq_zero hb hb0)
    exfalso
    have ha1 : a.totalDegree ≤ 1 := by omega
    have hb1 : b.totalDegree ≤ 1 := by omega
    apply no_first_order_factorization hd ht
    refine ⟨coeff 0 a, coeff 0 b, fun i => coeff (Finsupp.single i 1) a,
      fun i => coeff (Finsupp.single i 1) b, fun ω => ?_⟩
    rw [← eval_helmholtzSymbolPoly, hab, map_mul, eval_of_totalDegree_le_one ha1,
      eval_of_totalDegree_le_one hb1]

/-- **`cor:no-first-order-cascade`(2), first sentence.** `1 + t²|ω|²` divides no nonzero product
of polynomials of degree at most one. -/
theorem no_first_order_cascade_2 {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) (k : ℕ)
    (F : Fin k → MvPolynomial (Fin d) ℂ) (hF : ∀ j, (F j).totalDegree ≤ 1)
    (hne : ∏ j, F j ≠ 0) : ¬ helmholtzSymbolPoly d t ∣ ∏ j, F j := by
  intro hdvd
  have hprime := (no_first_order_cascade_1 hd ht).prime
  obtain ⟨j, _, hj⟩ := (hprime.dvd_finsetProd_iff F).1 hdvd
  have hFj : F j ≠ 0 := (Finset.prod_ne_zero_iff.1 hne) j (Finset.mem_univ j)
  have := totalDegree_le_of_dvd_of_isDomain hj hFj
  have := two_le_totalDegree_helmholtzSymbolPoly hd ht
  have := hF j
  omega

/-- A polynomial vanishing at every real point is zero. -/
theorem eq_zero_of_eval_real {P : MvPolynomial (Fin d) ℂ}
    (h : ∀ ω : Fin d → ℝ, eval (fun i => (ω i : ℂ)) P = 0) : P = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset P
    (fun i => (Finset.range (P.degreeOf i + 1)).image (fun n : ℕ => (n : ℂ))) (fun i => ?_) ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    omega
  · intro x hx
    choose n _ hn using fun i => Finset.mem_image.1 (hx i)
    have : x = fun i => (((n i : ℝ)) : ℂ) := by
      funext i; rw [← hn i]; push_cast; rfl
    rw [this]
    exact h _

/-- **`cor:no-first-order-cascade`(2), the quotient.** For no polynomials `N_1, …, N_k` and nonzero
`D_1, …, D_k` of degree at most one with complex coefficients is
`∏ N_j(ω) / ∏ D_j(ω) = (1 + t²|ω|²)⁻¹` at every `ω ∈ ℝ^d` where no `D_j` vanishes. -/
theorem no_first_order_cascade_2_quotient {d : ℕ} (hd : 2 ≤ d) {t : ℝ} (ht : 0 < t) :
    ¬ ∃ (k : ℕ) (N D : Fin k → MvPolynomial (Fin d) ℂ),
      (∀ j, (N j).totalDegree ≤ 1) ∧ (∀ j, (D j).totalDegree ≤ 1) ∧ (∀ j, D j ≠ 0) ∧
      ∀ ω : Fin d → ℝ, (∀ j, MvPolynomial.eval (fun i => (ω i : ℂ)) (D j) ≠ 0) →
        (∏ j, MvPolynomial.eval (fun i => (ω i : ℂ)) (N j)) /
            (∏ j, MvPolynomial.eval (fun i => (ω i : ℂ)) (D j)) =
          (((1 + t ^ 2 * ∑ i, ω i ^ 2)⁻¹ : ℝ) : ℂ) := by
  rintro ⟨k, N, D, _, hD, hD0, hq⟩
  have hprod : ∏ j, D j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hD0 j
  apply no_first_order_cascade_2 hd ht k D hD hprod
  set Q := helmholtzSymbolPoly d t * ∏ j, N j - ∏ j, D j with hQ
  have hR : Q * ∏ j, D j = 0 := by
    apply eq_zero_of_eval_real
    intro ω
    rw [map_mul, map_prod]
    by_cases hz : ∀ j, eval (fun i => (ω i : ℂ)) (D j) ≠ 0
    · have hpz : ∏ j, eval (fun i => (ω i : ℂ)) (D j) ≠ 0 :=
        Finset.prod_ne_zero_iff.2 fun j _ => hz j
      have e := hq ω hz
      have hpos : (0 : ℝ) < 1 + t ^ 2 * ∑ i, ω i ^ 2 := by positivity
      have hpos' : (((1 + t ^ 2 * ∑ i, ω i ^ 2 : ℝ)) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [div_eq_iff hpz, Complex.ofReal_inv] at e
      rw [hQ, map_sub, map_mul, map_prod, map_prod, eval_helmholtzSymbolPoly, e]
      field_simp
      ring
    · push Not at hz
      obtain ⟨j, hj⟩ := hz
      rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  have hQ0 : Q = 0 := (mul_eq_zero.1 hR).resolve_right hprod
  exact ⟨∏ j, N j, (sub_eq_zero.1 hQ0).symm⟩

end Pyramids
