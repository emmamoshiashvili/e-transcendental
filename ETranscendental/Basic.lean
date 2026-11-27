/-
Copyright (c) 2026 BeautifulPrinessxx. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: BeautifulPrinessxx
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Nat.Prime.Int
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
public import Mathlib.RingTheory.Algebraic.Basic
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Transcendence of `e`

We prove that `e = Real.exp 1` is transcendental (Hermite, 1873), item 67 of the
"100 theorems" list.

The analytic input is `LindemannWeierstrass.exp_polynomial_approx`: for `f : ℤ[X]` with
`f(0) ≠ 0` and every large prime `p`, there are `n : ℤ` with `p ∤ n` and `g : ℤ[X]` such that
`n • exp r - p • g(r)` is at most `c ^ p / (p - 1)!` in norm at every complex root `r` of `f`.

## Main results

* `LindemannWeierstrass.intCast_add_sum_mul_exp_ne_zero`: if `S` is a finite set of nonzero
  integers and `a ≠ 0` is an integer, then `a + ∑ t ∈ S, bₜ * exp t ≠ 0` for all integers `bₜ`.
* `Real.transcendental_exp_one`: `e` is transcendental over `ℤ`.

## Proof sketch

Suppose `a + ∑ t ∈ S, bₜ eᵗ = 0`. Apply the approximation lemma to `f = ∏ t ∈ S, (X - t)`.
For a large prime `p`, the integer `M = n a + p ∑ t ∈ S, bₜ g(t)` equals
`-∑ t ∈ S, bₜ (n eᵗ - p g(t))`, so `|M| ≤ (∑ |bₜ|) c ^ p / (p - 1)! < 1`.
But `p ∤ M` since `p ∤ n` and `p ∤ a`, so `M ≠ 0`, a contradiction.

For `e` itself, write `q(e) = ∑ aₖ eᵏ = 0`, divide by `eʲ` where `j` is the trailing degree
of `q`, and apply the lemma with `S = {k - j | k ≠ j}`.

## References

* [C. Hermite, *Sur la fonction exponentielle*][hermite1873]
* [N. Jacobson, *Basic Algebra I*, 4.12][jacobson1974]
-/

public section

open Polynomial Complex Filter

open scoped Nat

namespace LindemannWeierstrass

/-- `|c| ^ n / n!` eventually lies below any positive bound, uniformly after scaling. -/
private lemma eventually_mul_pow_div_factorial_lt_one (A c : ℝ) :
    ∀ᶠ n : ℕ in atTop, A * (|c| ^ n / n !) < 1 := by
  have h := (FloorSemiring.tendsto_pow_div_factorial_atTop |c|).const_mul A
  rw [mul_zero] at h
  exact h.eventually (gt_mem_nhds one_pos)

/-- If `S` is a finite set of nonzero integers and `a` is a nonzero integer, then
`a + ∑ t ∈ S, b t * exp t` is nonzero for every choice of integer coefficients `b`.

This is Hermite's argument, with the analytic estimate supplied by `exp_polynomial_approx`. -/
theorem intCast_add_sum_mul_exp_ne_zero {S : Finset ℤ} (hS : 0 ∉ S) (b : ℤ → ℤ) {a : ℤ}
    (ha : a ≠ 0) : (a : ℂ) + ∑ t ∈ S, (b t : ℂ) * exp t ≠ 0 := by
  intro hsum
  -- the auxiliary polynomial with roots `S`
  let f : ℤ[X] := ∏ t ∈ S, (X - C t)
  have hf_monic : f.Monic := monic_prod_of_monic _ _ fun t _ ↦ monic_X_sub_C t
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, eval_prod, eval_sub, eval_X, eval_C, zero_sub, Finset.prod_ne_zero_iff,
      neg_ne_zero]
    exact fun t ht h ↦ hS (h ▸ ht)
  have hroot : ∀ t ∈ S, (t : ℂ) ∈ f.aroots ℂ := fun t ht ↦ by
    rw [mem_aroots]
    refine ⟨hf_monic.ne_zero, ?_⟩
    rw [map_prod]
    exact Finset.prod_eq_zero ht (by simp)
  obtain ⟨c, hc⟩ := exp_polynomial_approx f hf0
  -- choose a large prime `p`
  let A : ℝ := ∑ t ∈ S, |(b t : ℝ)|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_mul_pow_div_factorial_lt_one ((A + 1) * |c|) c)
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + (f.eval 0).natAbs + a.natAbs + 2)
  obtain ⟨n, hn, g, -, hg⟩ := hc p (by omega) hp
  have hgt : ∀ t : ℤ, aeval (t : ℂ) g = ((g.eval t : ℤ) : ℂ) := fun t ↦ by
    rw [show (t : ℂ) = algebraMap ℤ ℂ t by simp, aeval_algebraMap_apply_eq_algebraMap_eval]
    simp
  -- the integer `M`
  let M : ℤ := n * a + p * ∑ t ∈ S, b t * g.eval t
  have hM : (M : ℂ) = -∑ t ∈ S, (b t : ℂ) * (n • exp t - p • aeval (t : ℂ) g) := by
    have hsum' : ∑ t ∈ S, (b t : ℂ) * exp t = -a := eq_neg_of_add_eq_zero_right hsum
    simp only [M, hgt, zsmul_eq_mul, nsmul_eq_mul, mul_sub, Finset.sum_sub_distrib]
    rw [show ∑ t ∈ S, (b t : ℂ) * (n * exp t) = n * ∑ t ∈ S, (b t : ℂ) * exp t by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      show ∑ t ∈ S, (b t : ℂ) * (p * ((g.eval t : ℤ) : ℂ)) =
          p * ∑ t ∈ S, (b t : ℂ) * ((g.eval t : ℤ) : ℂ) by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hsum']
    push_cast
    ring
  -- `M` is small
  have hM_lt : ‖(M : ℂ)‖ < 1 := by
    rw [hM, norm_neg]
    calc ‖∑ t ∈ S, (b t : ℂ) * (n • exp t - p • aeval (t : ℂ) g)‖
        ≤ ∑ t ∈ S, |(b t : ℝ)| * (c ^ p / (p - 1)!) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht ↦ ?_)
          rw [norm_mul, norm_intCast]
          exact mul_le_mul_of_nonneg_left (hg (hroot t ht)) (abs_nonneg _)
      _ = A * (c ^ p / (p - 1)!) := by rw [Finset.sum_mul]
      _ ≤ A * (|c| ^ p / (p - 1)!) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_pow c p).le) (by positivity))
            hA
      _ ≤ (A + 1) * (|c| ^ p / (p - 1)!) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (A + 1) * |c| * (|c| ^ (p - 1) / (p - 1)!) := by
          rw [show |c| ^ p = |c| * |c| ^ (p - 1) by
            rw [← pow_succ', Nat.sub_add_cancel hp.one_le]]
          ring
      _ < 1 := hN (p - 1) (by omega)
  -- but `M` is a nonzero integer, since `p ∤ M`
  have hpM : ¬ (p : ℤ) ∣ M := by
    rw [dvd_add_left (dvd_mul_right _ _)]
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
    · exact hn h
    · have := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) (Int.natAbs_dvd_natAbs.mpr h)
      simp only [Int.natAbs_natCast] at this
      omega
  have hM0 : M ≠ 0 := fun h ↦ hpM (h ▸ dvd_zero _)
  have : (1 : ℝ) ≤ ‖(M : ℂ)‖ := by
    rw [norm_intCast]
    exact_mod_cast Int.one_le_abs hM0
  linarith

end LindemannWeierstrass

namespace Real

/-- Evaluating an integer polynomial at `e`, viewed in `ℂ`, gives `∑ aₖ eᵏ`. -/
private lemma ofReal_aeval_exp_one (q : ℤ[X]) :
    ((aeval (exp 1) q : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (q.natDegree + 1), (q.coeff k : ℂ) * cexp k := by
  rw [aeval_eq_sum_range, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul, Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_exp, Complex.ofReal_one, ← Complex.exp_natCast_mul, mul_one]

/-- **Hermite's theorem**: `e` is transcendental. -/
theorem transcendental_exp_one : Transcendental ℤ (exp 1) := by
  rintro ⟨q, hq0, hq⟩
  let j := q.natTrailingDegree
  let R := (Finset.range (q.natDegree + 1)).erase j
  have hj : j ∈ Finset.range (q.natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (natTrailingDegree_le_natDegree q))
  -- `q(e) = 0` becomes `a_j + ∑_{k ≠ j} a_k e^(k - j) = 0`
  have hsum : (q.coeff j : ℂ) + ∑ k ∈ R, (q.coeff k : ℂ) * cexp ((k : ℤ) - j : ℤ) = 0 := by
    have h := ofReal_aeval_exp_one q
    rw [hq, ofReal_zero,
      ← Finset.add_sum_erase _ (fun k ↦ (q.coeff k : ℂ) * cexp k) hj] at h
    have key : ((q.coeff j : ℂ) + ∑ k ∈ R, (q.coeff k : ℂ) * cexp ((k : ℤ) - j : ℤ)) * cexp j =
        (q.coeff j : ℂ) * cexp j + ∑ k ∈ R, (q.coeff k : ℂ) * cexp k := by
      rw [add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    exact (mul_eq_zero.mp (key.trans h.symm)).resolve_right (Complex.exp_ne_zero _)
  -- reindex by `t = k - j`
  let S := R.image fun k : ℕ ↦ (k : ℤ) - j
  have hinj : Set.InjOn (fun k : ℕ ↦ (k : ℤ) - j) R := fun x _ y _ h ↦ by simpa using h
  have hS : 0 ∉ S := by
    simp only [S, R, Finset.mem_image, Finset.mem_erase, not_exists, not_and]
    intro k hk h
    exact hk.1 (by omega)
  refine LindemannWeierstrass.intCast_add_sum_mul_exp_ne_zero hS (fun t ↦ q.coeff (t + j).toNat)
    (trailingCoeff_ne_zero.mpr hq0) ?_
  rw [Finset.sum_image hinj]
  refine Eq.trans ?_ hsum
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by simp

end Real
