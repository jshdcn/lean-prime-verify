import Mathlib

open scoped BigOperators
open Nat Finset

namespace Probe

noncomputable section

#check @Complex.exp_eq_exp_ℂ
#check @NormedSpace.expSeries_div_hasSum_exp
#check @Complex.re_tsum

example (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp (𝕂 := ℚ) (𝔸 := ℝ) x
  simpa using h

example (x : ℝ) : Real.exp x = (NormedSpace.exp (x : ℂ)).re := by
  rw [Real.exp, Complex.exp_eq_exp_ℂ]

def taylor (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma taylor_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ taylor x n := by
  dsimp [taylor]; positivity

lemma taylor_succ (x : ℝ) (n : ℕ) :
    taylor x (n + 1) = taylor x n * (x / ((n : ℝ) + 1)) := by
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((n.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [taylor, pow_succ, hfac]
  field_simp [h1, h2]
  ring

lemma geom_range_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, y ^ i) ≤ 1 / (1 - y) := by
  have h1 : (0 : ℝ) < 1 - y := by linarith
  have hmul : (∑ i ∈ Finset.range N, y ^ i) * (1 - y) = 1 - y ^ N :=
    geom_sum_mul_of_le_one hy1.le N
  rw [le_div_iff₀ h1, hmul]
  have hpow : y ^ N ≤ 1 := pow_le_one₀ hy0 hy1.le
  linarith

lemma taylor_geom_bound {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) (hkx : x < (k : ℝ)) :
    ∀ n : ℕ, k ≤ n → taylor x n ≤ taylor x k * (x / (k : ℝ)) ^ (n - k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [taylor]
  | succ n hn ih =>
      have hstep : taylor x (n + 1) ≤ taylor x n * (x / (k : ℝ)) := by
        rw [taylor_succ x n]
        have hle : x / ((n : ℝ) + 1) ≤ x / (k : ℝ) :=
          div_le_div_left' (by exact_mod_cast hn) x
        exact mul_le_mul_of_nonneg_left hle (taylor_nonneg hx n)
      calc taylor x (n + 1)
          ≤ taylor x n * (x / (k : ℝ)) := hstep
        _ ≤ (taylor x k * (x / (k : ℝ)) ^ (n - k)) * (x / (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_right ih
            positivity
        _ = taylor x k * (x / (k : ℝ)) ^ (n + 1 - k) := by
            rw [mul_assoc, ← pow_succ, show n - k + 1 = n + 1 - k by omega]

lemma taylor_summable {x : ℝ} (hx : 0 ≤ x) : Summable (taylor x) := by
  set k : ℕ := ⌊x⌋₊ + 1 with hkdef
  have hk1 : 1 ≤ k := by rw [hkdef]; omega
  have hkx : x < (k : ℝ) := by
    rw [hkdef]; push_cast
    exact Nat.lt_floor_add_one x
  have hy0 : (0 : ℝ) ≤ x / (k : ℝ) := by positivity
  have hy1 : x / (k : ℝ) < 1 := by
    rw [div_lt_one (by positivity : (0 : ℝ) < (k : ℝ))]
    exact hkx
  refine summable_of_sum_range_le
    (c := (∑ n ∈ Finset.range k, taylor x n) + taylor x k * (1 / (1 - x / (k : ℝ))))
    (fun n => taylor_nonneg hx n) ?_
  intro N
  have hden : (0 : ℝ) < 1 - x / (k : ℝ) := by linarith
  rcases le_or_lt N k with h | h
  · have hsub : Finset.range N ⊆ Finset.range k := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h)
    calc ∑ n ∈ Finset.range N, taylor x n
        ≤ ∑ n ∈ Finset.range k, taylor x n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => taylor_nonneg hx i)
      _ ≤ (∑ n ∈ Finset.range k, taylor x n) + taylor x k * (1 / (1 - x / (k : ℝ))) := by
          have hnn : 0 ≤ taylor x k * (1 / (1 - x / (k : ℝ))) := by positivity
          linarith
  · have hsplit : ∑ n ∈ Finset.range N, taylor x n
        = ∑ n ∈ Finset.range k, taylor x n + ∑ n ∈ Finset.Ico k N, taylor x n := by
      rw [Finset.sum_range_add_sum_Ico (f := taylor x) (Nat.le_of_lt h)]
    have hIco : ∑ n ∈ Finset.Ico k N, taylor x n
        ≤ taylor x k * (1 / (1 - x / (k : ℝ))) := by
      rw [Finset.sum_Ico_eq_sum_range (f := taylor x) k N]
      have hstep : ∀ j ∈ Finset.range (N - k),
          taylor x (k + j) ≤ taylor x k * (x / (k : ℝ)) ^ j := by
        intro j hj
        have hjb := taylor_geom_bound hx hk1 hkx (k + j) (by omega)
        rw [show k + j - k = j by omega] at hjb
        exact hjb
      calc ∑ j ∈ Finset.range (N - k), taylor x (k + j)
          ≤ ∑ j ∈ Finset.range (N - k), taylor x k * (x / (k : ℝ)) ^ j :=
            Finset.sum_le_sum hstep
        _ = taylor x k * ∑ j ∈ Finset.range (N - k), (x / (k : ℝ)) ^ j := by
            rw [Finset.mul_sum]
        _ ≤ taylor x k * (1 / (1 - x / (k : ℝ))) := by
            apply mul_le_mul_of_nonneg_left (geom_range_le hy0 hy1 (N - k))
            exact taylor_nonneg hx k
    rw [hsplit]
    linarith

end

end Probe
