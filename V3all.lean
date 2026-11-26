/-
  按原文《关于全体质数的倒数之和的探索与证明》的思路形式化：
  全体质数倒数之和发散（质倒级数 r = +∞）。

  六步与原文对应关系：
    第 1 段（调和级数发散）：harmonic_not_summable，自证，不引 Mathlib 结论
    第 6-7 段（分解为有平方/无平方两部分）：oddVec（挂单的质因数）、evenVec（能用 2 除的部分）
    第 8-9 段（无平方部分的上界）：sqfree_le_taylor，落到原文那个级数 r/1! + r²/2! + r³/3! + ⋯
    第 10 段（有平方部分用欧拉级数）：euler_series_summable，按原文裂项相消自证 1+1/4+1/9+⋯ < 2
    第 11-12 段（反证收尾）：not_summable
    第 12 段的几何截断（若 r<∞，取 k-1 ≤ r < k，尾巴按 (r/k)^n 压缩）：
      taylor_geom_bound / taylor_summable，自证，不引 summable_pow_div_factorial

  结论形式：partial_sum_unbounded 即原文的 r = +∞（部分和无界）。
-/
import Mathlib

open scoped BigOperators ENNReal NNReal
open Nat Finset

namespace EulerPrimeRecip

noncomputable section

/-- ≤ N 的素数（作子类型，用于有限乘积/求和）。 -/
abbrev Idx (N : ℕ) := {p // p ∈ (Finset.range (N+1)).filter Nat.Prime}

/-- m = ∏_{p∈support} p^{factorization p}。 -/
lemma prod_factorization_eq (m : ℕ) (hm : m ≠ 0) :
    (m : ℕ) = m.factorization.prod (fun p k => p ^ k) :=
  (Nat.prod_factorization_pow_eq_self hm).symm

/-- 原文「无平方部分」的指数：v_p mod 2（挂单的质因数，指数 0 或 1）。 -/
def oddVec (N m : ℕ) (p : Idx N) : Fin 2 :=
  ⟨m.factorization (p : ℕ) % 2, Nat.mod_lt _ (by norm_num)⟩

/-- 原文「平方部分」的指数：⌊v_p/2⌋（能用 2 除的部分），截断到 [0,N]。 -/
def evenVec (N m : ℕ) (p : Idx N) : Fin (N+1) :=
  ⟨min (m.factorization (p : ℕ) / 2) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

lemma evenVec_apply (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) (p : Idx N) :
    (evenVec N m p : ℕ) = m.factorization (p : ℕ) / 2 := by
  change min (m.factorization (p : ℕ) / 2) N = m.factorization (p : ℕ) / 2
  apply Nat.min_eq_left
  have hm0 : m ≠ 0 := by omega
  have hlt : m.factorization (p : ℕ) < m := Nat.factorization_lt (p : ℕ) hm0
  omega

/-- 唯一分解展开：1/m = ∏_{p≤N} (1/p)^{v_p(m)}。 -/
lemma one_div_eq_prod (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (1 : ℝ) / (m : ℕ) = ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (m.factorization (p : ℕ)) := by
  have hm0 : m ≠ 0 := by omega
  have hsupp : m.factorization.support ⊆ (Finset.range (N+1)).filter Nat.Prime := by
    intro p hp
    have hpp : p.Prime := by
      by_contra hnp
      have hz : m.factorization p = 0 := (Nat.factorization_eq_zero_iff m p).2 (Or.inl hnp)
      exact (Finsupp.mem_support_iff.mp hp) hz
    have hpdvd : p ∣ m := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpp⟩
  have hprod_eq : (∏ p ∈ m.factorization.support, p ^ m.factorization p) =
      ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, p ^ m.factorization p := by
    exact Finset.prod_subset hsupp (by
      intro p hpS hpnot
      have hz : m.factorization p = 0 := by
        by_contra hn
        exact hpnot (Finsupp.mem_support_iff.mpr hn)
      change p ^ m.factorization p = 1
      rw [hz]
      simp)
  have hnat : m = ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, p ^ m.factorization p := by
    calc
      m = m.factorization.prod (fun p k => p ^ k) := prod_factorization_eq m hm0
      _ = ∏ p ∈ m.factorization.support, p ^ m.factorization p := by rw [Finsupp.prod]
      _ = ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, p ^ m.factorization p := hprod_eq
  have hnatR : (m : ℝ) = ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, ((p : ℕ) : ℝ) ^ m.factorization p := by
    exact_mod_cast hnat
  rw [one_div]
  rw [show (∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ m.factorization (p : ℕ)) =
      ∏ p ∈ (Finset.range (N+1)).filter Nat.Prime, ((1 : ℝ) / (p : ℕ)) ^ m.factorization p by
    rw [← Finset.prod_attach ((Finset.range (N+1)).filter Nat.Prime) (fun p : ℕ => (1 / (p : ℝ)) ^ m.factorization p)]
    rfl]
  simp_rw [one_div]
  simp_rw [inv_pow]
  rw [Finset.prod_inv_distrib]
  rw [← hnatR]

/-- (oddVec, evenVec) 在 [1,N] 上单射：由 v = (v mod 2) + 2·(v/2) 唯一恢复 v。 -/
lemma odd_even_inj (N : ℕ) :
    Set.InjOn (fun m => (oddVec N m, evenVec N m)) (↑(Finset.Icc 1 N) : Set ℕ) := by
  intro m hm m' hm' heq
  have hmI := Finset.mem_Icc.mp hm
  have hm'I := Finset.mem_Icc.mp hm'
  have hm0 : m ≠ 0 := by omega
  have hm'0 : m' ≠ 0 := by omega
  change (oddVec N m, evenVec N m) = (oddVec N m', evenVec N m') at heq
  apply Nat.eq_of_factorization_eq hm0 hm'0
  intro p
  by_cases hpprime : p.Prime
  · by_cases hpS : p ∈ (Finset.range (N+1)).filter Nat.Prime
    · let pp : Idx N := ⟨p, hpS⟩
      have hodd : (m.factorization p % 2) = (m'.factorization p % 2) := by
        have h := congrArg Prod.fst heq
        have h2 := congrFun h pp
        change oddVec N m pp = oddVec N m' pp at h2
        exact congrArg Fin.val h2
      have heven : (m.factorization p / 2) = (m'.factorization p / 2) := by
        have h := congrArg Prod.snd heq
        have h2 := congrFun h pp
        change evenVec N m pp = evenVec N m' pp at h2
        have h2v := congrArg Fin.val h2
        change (evenVec N m pp : ℕ) = (evenVec N m' pp : ℕ) at h2v
        rw [evenVec_apply N m hmI.1 hmI.2 pp, evenVec_apply N m' hm'I.1 hm'I.2 pp] at h2v
        exact h2v
      calc
        m.factorization p = m.factorization p % 2 + 2 * (m.factorization p / 2) := (Nat.mod_add_div _ 2).symm
        _ = m'.factorization p % 2 + 2 * (m'.factorization p / 2) := by rw [hodd, heven]
        _ = m'.factorization p := Nat.mod_add_div _ 2
    · have hpgtN : N < p := by
        by_contra hle
        exact hpS (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpprime⟩)
      rw [Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hmI.2 hpgtN),
          Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hm'I.2 hpgtN)]
  · rw [(Nat.factorization_eq_zero_iff m p).2 (Or.inl hpprime),
        (Nat.factorization_eq_zero_iff m' p).2 (Or.inl hpprime)]

/-- 原文核心分解：调和级数 ≤ (无平方部分) × (平方部分)。
    无平方部分指数取 v mod 2（挂单），平方部分指数取 v/2。 -/
lemma harmonic_le_sqfree_mul_sq (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ)) ≤
      (∑ r : Idx N → Fin 2, ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)) *
      (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
  let A : (Idx N → Fin 2) → ℝ := fun r => ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)
  let B : (Idx N → Fin (N+1)) → ℝ := fun q => ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)
  have hA : ∀ r, 0 ≤ A r := by
    intro r; dsimp [A]; exact Finset.prod_nonneg fun p hp => pow_nonneg (by positivity) _
  have hB : ∀ q, 0 ≤ B q := by
    intro q; dsimp [B]; exact Finset.prod_nonneg fun p hp => pow_nonneg (by positivity) _
  have hpoint : ∀ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ) = A (oddVec N m) * B (evenVec N m) := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    rw [one_div_eq_prod N m hmI.1 hmI.2]
    dsimp [A, B]
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hoddv : (oddVec N m p : ℕ) = m.factorization (p : ℕ) % 2 := rfl
    have hevenv : (evenVec N m p : ℕ) = m.factorization (p : ℕ) / 2 :=
      evenVec_apply N m hmI.1 hmI.2 p
    rw [hoddv, hevenv]
    change ((1 : ℝ) / (p : ℕ)) ^ (m.factorization (p : ℕ)) =
      ((1 : ℝ) / (p : ℕ)) ^ (m.factorization (p : ℕ) % 2) *
        (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (m.factorization (p : ℕ) / 2)
    rw [← pow_mul, ← pow_add]
    congr 1
    exact (Nat.mod_add_div (m.factorization (p : ℕ)) 2).symm
  calc
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ))
        = ∑ m ∈ Finset.Icc 1 N, A (oddVec N m) * B (evenVec N m) := by
            apply Finset.sum_congr rfl; intro m hm; exact hpoint m hm
    _ = ∑ x ∈ Finset.image (fun m => (oddVec N m, evenVec N m)) (Finset.Icc 1 N), A x.1 * B x.2 := by
            rw [Finset.sum_image]; exact odd_even_inj N
    _ ≤ ∑ x ∈ (Finset.univ : Finset ((Idx N → Fin 2) × (Idx N → Fin (N+1)))), A x.1 * B x.2 := by
            apply Finset.sum_le_sum_of_subset_of_nonneg
            · intro x hx; simp
            · intro x hxuniv hxnot
              exact mul_nonneg (hA x.1) (hB x.2)
    _ = ∑ x : (Idx N → Fin 2) × (Idx N → Fin (N+1)), A x.1 * B x.2 := by simp
    _ = ∑ r : Idx N → Fin 2, ∑ q : Idx N → Fin (N+1), A r * B q := by
            rw [Fintype.sum_prod_type]
    _ = (∑ r : Idx N → Fin 2, A r) * (∑ q : Idx N → Fin (N+1), B q) := by
            rw [Fintype.sum_mul_sum]

/-- 原文第 9 段：无平方部分 = ∏_{p≤N}(1 + 1/p)。
    因为对每个素数，指数 r(p)∈{0,1}，局部和 = 1 + 1/p。 -/
lemma sqfree_sum_eq_prod (N : ℕ) :
    (∑ r : Idx N → Fin 2, ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)) =
      ∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ)) := by
  rw [← Fintype.prod_sum (fun p : Idx N => fun k : Fin 2 => ((1 : ℝ) / (p : ℕ)) ^ (k : ℕ))]
  apply Finset.prod_congr rfl
  intro p hp
  simp [Fin.sum_univ_two]

/-- 原文第 11 段：指数向量 q ↦ b = ∏_{p≤N} p^{q(p)}（平方部分的根）。 -/
def sqVal (N : ℕ) (q : Idx N → Fin (N+1)) : ℕ :=
  ∏ p : Idx N, (p : ℕ) ^ (q p : ℕ)

lemma sqVal_ne_zero (N : ℕ) (q : Idx N → Fin (N+1)) : sqVal N q ≠ 0 := by
  dsimp [sqVal]
  exact Finset.prod_ne_zero_iff.2 (by
    intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.1 p.2).2.ne_zero))

/-- b = ∏p^{q(p)} 在素数 p 处的 factorization 恰为 q(p)。 -/
lemma sqVal_factorization (N : ℕ) (q : Idx N → Fin (N+1)) (p : Idx N) :
    (sqVal N q).factorization (p : ℕ) = (q p : ℕ) := by
  have hfac : (sqVal N q).factorization =
      ∑ x : Idx N, ((x : ℕ) ^ (q x : ℕ)).factorization := by
    dsimp [sqVal]
    exact Nat.factorization_prod (by
      intro x hx
      exact pow_ne_zero _ (by exact_mod_cast (Finset.mem_filter.1 x.2).2.ne_zero))
  have hEval : (sqVal N q).factorization (p : ℕ) =
      ∑ x : Idx N, ((x : ℕ) ^ (q x : ℕ)).factorization (p : ℕ) := by
    rw [hfac]
    simpa using (Finset.sum_apply (p : ℕ) Finset.univ (fun x : Idx N => ((x : ℕ) ^ (q x : ℕ)).factorization))
  rw [hEval]
  rw [Finset.sum_eq_single p]
  · change ((p : ℕ) ^ (q p : ℕ)).factorization (p : ℕ) = (q p : ℕ)
    rw [Nat.factorization_pow]
    change (q p : ℕ) * (p : ℕ).factorization (p : ℕ) = (q p : ℕ)
    rw [Nat.Prime.factorization_self (Finset.mem_filter.1 p.2).2]
    ring
  · intro b hb hbp
    change ((b : ℕ) ^ (q b : ℕ)).factorization (p : ℕ) = 0
    rw [Nat.factorization_pow]
    change (q b : ℕ) * (b : ℕ).factorization (p : ℕ) = 0
    have hbprime : Nat.Prime (b : ℕ) := (Finset.mem_filter.1 b.2).2
    have hbne : (b : ℕ) ≠ (p : ℕ) := by
      intro h; apply hbp; ext; exact h
    have hnotdvd : ¬(p : ℕ) ∣ (b : ℕ) := by
      intro hd
      rcases (Nat.dvd_prime hbprime).1 hd with h1 | heq
      · exact (Finset.mem_filter.1 p.2).2.ne_one h1
      · exact hbne heq.symm
    rw [Nat.factorization_eq_zero_of_not_dvd hnotdvd]
    ring
  · intro hpnot
    simp at hpnot

/-- q ↦ sqVal q 单射。 -/
lemma sqVal_inj (N : ℕ) : Function.Injective (sqVal N) := by
  intro q q' heq
  funext p
  have hf : (sqVal N q).factorization (p : ℕ) = (sqVal N q').factorization (p : ℕ) := by rw [heq]
  rw [sqVal_factorization N q p, sqVal_factorization N q' p] at hf
  exact Fin.ext hf

/-- 指数向量对应的项 = 1/(sqVal q)²。 -/
lemma expvec_term_eq (N : ℕ) (q : Idx N → Fin (N+1)) :
    (∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) =
      (1 : ℝ) / ((sqVal N q : ℕ) : ℝ) ^ 2 := by
  have hval : (sqVal N q : ℝ) = ∏ p : Idx N, ((p : ℕ) : ℝ) ^ (q p : ℕ) := by
    dsimp [sqVal]
    exact_mod_cast rfl
  have hbase : (∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (q p : ℕ)) = (1 : ℝ) / (sqVal N q : ℝ) := by
    rw [hval, one_div, ← Finset.prod_inv_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    rw [one_div, inv_pow]
  calc
    (∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ))
        = ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ (q p : ℕ)) ^ 2 := by
            apply Finset.prod_congr rfl
            intro p hp
            rw [show (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ) =
                ((1 : ℝ) / (p : ℕ)) ^ (2 * (q p : ℕ)) by rw [pow_mul]]
            rw [show (((1 : ℝ) / (p : ℕ)) ^ (q p : ℕ)) ^ 2 =
                ((1 : ℝ) / (p : ℕ)) ^ ((q p : ℕ) * 2) by rw [pow_mul]]
            congr 1
            ring
    _ = (∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (q p : ℕ)) ^ 2 := by
            rw [Finset.prod_pow]
    _ = ((1 : ℝ) / (sqVal N q : ℝ)) ^ 2 := by rw [hbase]
    _ = (1 : ℝ) / ((sqVal N q : ℕ) : ℝ) ^ 2 := by
            rw [div_pow]
            simp

/-- 原文第 3 段（调和级数发散，通用分块放缩）：
    1+1/2+(1/3+1/4)+⋯ > 1+1/2+(1/4+1/4)+⋯。
    即块 (N+1,…,2N) 里 N 项每项 ≥ 1/(2N)，得 H_{2N} ≥ H_N + 1/2。
    （原文第 4 段的自比较式只给出「级数大于自身」，即 H_{2N} > H_N；
     它不含可直接使用的增量，故这里取量化版。） -/
lemma harmonic_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  intro hs
  let H : ℕ → ℝ := fun N => ∑ n ∈ Finset.range (N + 1), (1 : ℝ) / (n : ℝ)
  have hdouble : ∀ N : ℕ, 1 ≤ N → H (2 * N) ≥ H N + (1 : ℝ) / 2 := by
    intro N hN
    have hIco : (∑ k ∈ Finset.Ico (N + 1) (2 * N + 1), (1 : ℝ) / (k : ℝ)) =
        H (2 * N) - H N := by
      dsimp [H]
      rw [Finset.sum_Ico_eq_sub (fun k => (1 : ℝ) / (k : ℝ)) (by omega : N + 1 ≤ 2 * N + 1)]
    have hcard : (Finset.Ico (N + 1) (2 * N + 1)).card = N := by
      simp
      omega
    have hconst : (∑ k ∈ Finset.Ico (N + 1) (2 * N + 1), (1 : ℝ) / (2 * N : ℕ)) =
        (N : ℝ) * ((1 : ℝ) / (2 * N : ℕ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
    have hNcast : ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) := by norm_num
    have hval : (N : ℝ) * ((1 : ℝ) / (2 * N : ℕ)) = (1 : ℝ) / 2 := by
      rw [hNcast]
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      field_simp [hN0]
    have hlower : (1 : ℝ) / 2 ≤ ∑ k ∈ Finset.Ico (N + 1) (2 * N + 1), (1 : ℝ) / (k : ℝ) := by
      calc
        (1 : ℝ) / 2 = ∑ k ∈ Finset.Ico (N + 1) (2 * N + 1), (1 : ℝ) / (2 * N : ℕ) := by
          rw [hconst, hval]
        _ ≤ ∑ k ∈ Finset.Ico (N + 1) (2 * N + 1), (1 : ℝ) / (k : ℝ) := by
          apply Finset.sum_le_sum
          intro k hk
          have hk_le : k ≤ 2 * N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hk).2
          have hk_ge1 : 1 ≤ k := by
            have := (Finset.mem_Ico.mp hk).1
            omega
          have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hk_ge1)
          exact one_div_le_one_div_of_le hkpos (by exact_mod_cast hk_le)
    rw [hIco] at hlower
    linarith
  have hgrowth : ∀ m : ℕ, H (2 ^ m) ≥ 1 + (m : ℝ) / 2 := by
    intro m
    induction m with
    | zero => norm_num [H]
    | succ m ih =>
        have hpow : 1 ≤ 2 ^ m := Nat.succ_le_of_lt (pow_pos (by norm_num : 0 < (2 : ℕ)) m)
        have hd := hdouble (2 ^ m) hpow
        have hp : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [Nat.pow_succ']
        rw [hp] at hd
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by norm_num
        rw [hcast]
        linarith
  let T : ℝ := ∑' n : ℕ, (1 : ℝ) / (n : ℝ)
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * (T - 1))
  have hg := hgrowth m
  have hb : H (2 ^ m) ≤ T := by
    dsimp [H, T]
    exact hs.sum_le_tsum (Finset.range (2 ^ m + 1)) (by intro i hi; positivity)
  linarith

/-- 原文第 10 段：欧拉级数 1 + 1/2² + 1/3² + … 收敛。
    作者方法（裂项相消）：对 n≥2，1/n² ≤ 1/(n(n-1)) = 1/(n-1) - 1/n，
    部分和 ≤ 2，故收敛。不引用 Real.summable_one_div_nat_pow。 -/
lemma euler_series_summable :
    Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) := by
  have hcomp : ∀ k : ℕ, (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    intro k
    have h1 : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have h2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    rw [show (1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ) =
        (1 : ℝ) / (((k + 1 : ℕ) : ℝ) * ((k + 2 : ℕ) : ℝ)) by
          push_cast
          field_simp
          ring]
    rw [pow_two]
    apply one_div_le_one_div_of_le (mul_pos h1 h2)
    have hle12 : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by norm_num
    nlinarith
  have hbound : ∀ N : ℕ, (∑ n ∈ Finset.range N, (1 : ℝ) / (n : ℝ) ^ 2) ≤ 2 := by
    intro N
    rcases N with _ | N
    · simp
    rcases N with _ | N
    · norm_num
    have hsplit : (∑ n ∈ Finset.range (N + 2), (1 : ℝ) / (n : ℝ) ^ 2) =
        1 + ∑ n ∈ Finset.Ico 2 (N + 2), (1 : ℝ) / (n : ℝ) ^ 2 := by
      rw [← Finset.sum_range_add_sum_Ico (fun n => (1 : ℝ) / (n : ℝ) ^ 2) (by omega : 2 ≤ N + 2)]
      norm_num
    rw [hsplit, Finset.sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel_right]
    have hle : (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 + k : ℕ) : ℝ) ^ 2) ≤
        ∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by
      apply Finset.sum_le_sum
      intro k hk
      simpa [add_comm, add_left_comm, add_assoc] using hcomp k
    have htel : (∑ k ∈ Finset.range N,
          ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ))) =
        (1 : ℝ) - (1 : ℝ) / (N + 1 : ℕ) := by
      have hh := Finset.sum_range_sub' (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) N
      convert hh using 1 <;> norm_num [Nat.cast_add]
    calc
      1 + (∑ k ∈ Finset.range N, (1 : ℝ) / ((2 + k : ℕ) : ℝ) ^ 2)
          ≤ 1 + ∑ k ∈ Finset.range N,
              ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) := by linarith
      _ = 1 + ((1 : ℝ) - (1 : ℝ) / (N + 1 : ℕ)) := by rw [htel]
      _ ≤ 2 := by
          have hnonneg : (0 : ℝ) ≤ (1 : ℝ) / (N + 1 : ℕ) := by positivity
          linarith
  exact summable_of_sum_range_le (fun n => by positivity) hbound

/-- 原文第 11 段：平方部分的有限和 ≤ 欧拉级数 ∑' 1/b²（有穷大）。 -/
lemma sq_sum_le_tsum (N : ℕ) :
    (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) ≤
      ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2 := by
  let S : Finset ℕ := Finset.univ.image (sqVal N)
  have hsum_image : (∑ q : Idx N → Fin (N+1), (1 : ℝ) / ((sqVal N q : ℕ) : ℝ) ^ 2) =
      ∑ b ∈ S, (1 : ℝ) / (b : ℝ) ^ 2 := by
    rw [Finset.sum_image]
    intro q _ q' _ h
    exact sqVal_inj N h
  have hsummable : Summable (fun b : ℕ => (1 : ℝ) / (b : ℝ) ^ 2) :=
    euler_series_summable
  have hle : (∑ b ∈ S, (1 : ℝ) / (b : ℝ) ^ 2) ≤ ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2 := by
    exact hsummable.sum_le_tsum S (by intro b hb; positivity)
  calc
    (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ))
        = ∑ q : Idx N → Fin (N+1), (1 : ℝ) / ((sqVal N q : ℕ) : ℝ) ^ 2 := by
            apply Fintype.sum_congr
            intro q
            exact expvec_term_eq N q
    _ = ∑ b ∈ S, (1 : ℝ) / (b : ℝ) ^ 2 := hsum_image
    _ ≤ ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2 := hle

/-- 原文那个级数的通项：r^n / n!（即 r/1! + r²/2! + r³/3! + ⋯ 的第 n 项）。 -/
def taylor (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

lemma taylor_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ taylor x n := by
  dsimp [taylor]; positivity

lemma taylor_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (n : ℕ) : taylor x n ≤ taylor y n := by
  have h1 : x ^ n ≤ y ^ n := pow_le_pow_left₀ hx hxy n
  have h2 : (0 : ℝ) ≤ ((n.factorial : ℝ))⁻¹ := by positivity
  simpa [taylor, div_eq_mul_inv] using mul_le_mul_of_nonneg_right h1 h2

/-- 相邻两项之比：taylor x (n+1) / taylor x n = x / (n+1)。 -/
lemma taylor_succ (x : ℝ) (n : ℕ) :
    taylor x (n + 1) = taylor x n * (x / ((n : ℝ) + 1)) := by
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have h1 : ((n.factorial : ℝ)) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h2 : ((n : ℝ) + 1) ≠ 0 := by positivity
  simp only [taylor, pow_succ, hfac]
  field_simp [h1, h2]

/-- 几何级数部分和 ≤ 1/(1-y)（原文把尾巴压成 (r/k)^n 时用的那个界）。 -/
lemma geom_range_le {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (N : ℕ) :
    (∑ i ∈ Finset.range N, y ^ i) ≤ 1 / (1 - y) := by
  have h1 : (0 : ℝ) < 1 - y := by linarith
  have hmul : (∑ i ∈ Finset.range N, y ^ i) * (1 - y) = 1 - y ^ N :=
    geom_sum_mul_of_le_one hy1.le N
  rw [le_div_iff₀ h1, hmul]
  have hpow : y ^ N ≤ 1 := pow_le_one₀ hy0 hy1.le
  have hpownn : (0 : ℝ) ≤ y ^ N := by positivity
  linarith

/-- 原文第 12 段的截断：k-1 ≤ r < k 时，n ≥ k 的项被 (r/k)^(n-k) 压缩。 -/
lemma taylor_geom_bound {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) (hkx : x < (k : ℝ)) :
    ∀ n : ℕ, k ≤ n → taylor x n ≤ taylor x k * (x / (k : ℝ)) ^ (n - k) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [taylor]
  | succ n hn ih =>
      have hstep : taylor x (n + 1) ≤ taylor x n * (x / (k : ℝ)) := by
        rw [taylor_succ x n]
        have hkn : (k : ℝ) ≤ (n : ℝ) + 1 := by
          have : k ≤ n + 1 := Nat.le_trans hn (Nat.le_succ n)
          exact_mod_cast this
        have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
        have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / (k : ℝ) :=
          one_div_le_one_div_of_le hkpos hkn
        have hr : x / ((n : ℝ) + 1) ≤ x / (k : ℝ) := by
          calc x / ((n : ℝ) + 1) = x * (1 / ((n : ℝ) + 1)) := by rw [div_eq_mul_one_div]
            _ ≤ x * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hinv hx
            _ = x / (k : ℝ) := by rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left hr (taylor_nonneg hx n)
      calc taylor x (n + 1)
          ≤ taylor x n * (x / (k : ℝ)) := hstep
        _ ≤ (taylor x k * (x / (k : ℝ)) ^ (n - k)) * (x / (k : ℝ)) := by
            apply mul_le_mul_of_nonneg_right ih
            positivity
        _ = taylor x k * (x / (k : ℝ)) ^ (n + 1 - k) := by
            rw [mul_assoc, ← pow_succ, show n - k + 1 = n + 1 - k by omega]

/-- 原文第 12 段：r 有限时，r/1! + r²/2! + ⋯ 收敛（前缀 + 压缩后的几何尾巴）。
    不引用 Real.summable_pow_div_factorial。 -/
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
  by_cases h : N ≤ k
  · have hsub : Finset.range N ⊆ Finset.range k := by
      intro i hi
      exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) h)
    calc ∑ n ∈ Finset.range N, taylor x n
        ≤ ∑ n ∈ Finset.range k, taylor x n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => taylor_nonneg hx i)
      _ ≤ (∑ n ∈ Finset.range k, taylor x n) + taylor x k * (1 / (1 - x / (k : ℝ))) := by
          have hnn : 0 ≤ taylor x k * (1 / (1 - x / (k : ℝ))) :=
            mul_nonneg (taylor_nonneg hx k) (le_of_lt (one_div_pos.mpr hden))
          linarith
  · have hlt : k < N := by omega
    have hsplit : ∑ n ∈ Finset.range N, taylor x n
        = ∑ n ∈ Finset.range k, taylor x n + ∑ n ∈ Finset.Ico k N, taylor x n := by
      rw [Finset.sum_range_add_sum_Ico (f := taylor x) (Nat.le_of_lt hlt)]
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

/-- 原文的级数与 exp 是同一个东西：∑ r^n/n! = e^r。 -/
set_option maxHeartbeats 2000000 in
lemma taylor_tsum_eq_exp (x : ℝ) : (∑' n, taylor x n) = Real.exp x := by
  have hsum : Summable (fun n : ℕ => ((n.factorial : ℝ)⁻¹ : ℂ) * (x : ℂ) ^ n) := by
    have h := NormedSpace.expSeries_summable' (𝕂 := ℂ) (𝔸 := ℂ) (x : ℂ)
    simpa [smul_eq_mul] using h
  calc (∑' n, taylor x n)
      = ∑' n, (((n.factorial : ℝ)⁻¹ : ℂ) * (x : ℂ) ^ n).re := by
          apply tsum_congr
          intro n
          simp [taylor, div_eq_mul_inv, Complex.ofReal_pow, Complex.ofReal_mul,
            Complex.ofReal_re, Complex.ofReal_inv]
    _ = ((∑' n, ((n.factorial : ℝ)⁻¹ : ℂ) * (x : ℂ) ^ n)).re :=
          (Complex.re_tsum hsum).symm
    _ = (NormedSpace.exp (x : ℂ)).re := by
          rw [NormedSpace.exp_eq_tsum]
    _ = (Complex.exp (x : ℂ)).re := by rw [Complex.exp_eq_exp_ℂ]
    _ = Real.exp x := rfl

/-- 原文第 9 段：无平方部分不过量地压在 r/1! + r²/2! + r³/3! + ⋯ 之下。
    原文的说法是「分母仅仅是为了排除重复考虑的情况……所以这个式子是过量的」：
    每个因子 1 + x ≤ e^x，相乘即 ∏(1+x_p) ≤ e^{Σx}，而 e^{Σx} 正是那个级数。 -/
lemma sqfree_le_taylor (N : ℕ) :
    (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) ≤
      ∑' n, taylor (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) n := by
  have hf : ∀ p : Idx N, (0 : ℝ) ≤ (1 : ℝ) / (p : ℕ) := fun p => by positivity
  calc (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ)))
      ≤ Real.exp (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) :=
        Real.prod_one_add_le_exp_sum Finset.univ (f := fun p : Idx N => (1 : ℝ) / (p : ℕ)) hf
    _ = ∑' n, taylor (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) n := (taylor_tsum_eq_exp _).symm

/-- 原文第 12 段反证收尾：若质倒级数在 ℝ 中可和（即 r < +∞），
    则无平方部分 ≤ 那个级数，平方部分 ≤ 欧拉级数，
    两个有穷大相乘，调和级数部分和一致有界，与调和级数发散矛盾。
    故 r = +∞。 -/
theorem not_summable : ¬ Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
  intro hsum
  let R : ℝ := ∑' p : Nat.Primes, (1 : ℝ) / (p : ℕ)
  let C : ℝ := ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2
  let T : ℝ := ∑' n, taylor R n
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  have hT_nonneg : 0 ≤ T := by dsimp [T]; rw [taylor_tsum_eq_exp R]; positivity
  have hpart : ∀ N : ℕ, (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ)) ≤ T * C := by
    intro N
    let e : Idx N → Nat.Primes := fun p => ⟨(p : ℕ), (Finset.mem_filter.1 p.2).2⟩
    have heinj : Function.Injective e := by
      intro p q h
      apply Subtype.ext
      exact congrArg (fun x : Nat.Primes => (x : ℕ)) h
    have hA : (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) ≤ R := by
      have himg : (∑ p : Idx N, (1 : ℝ) / ((e p : Nat.Primes) : ℕ)) =
          ∑ b ∈ (Finset.univ.image e), (1 : ℝ) / (b : ℕ) := by
        rw [Finset.sum_image]
        intro p _ q _ h
        exact heinj h
      calc
        (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) = ∑ p : Idx N, (1 : ℝ) / ((e p : Nat.Primes) : ℕ) := by
            apply Fintype.sum_congr; intro p; rfl
        _ = ∑ b ∈ (Finset.univ.image e), (1 : ℝ) / (b : ℕ) := himg
        _ ≤ ∑' q : Nat.Primes, (1 : ℝ) / (q : ℕ) := hsum.sum_le_tsum _ (by intro q hq; positivity)
        _ = R := rfl
    have hCsum : (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) ≤ C := by
      simpa [C] using sq_sum_le_tsum N
    have hSnn : (0 : ℝ) ≤ ∑ p : Idx N, (1 : ℝ) / (p : ℕ) := by positivity
    have hA2 : (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) ≤ T := by
      calc (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ)))
          ≤ ∑' n, taylor (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) n := sqfree_le_taylor N
        _ ≤ ∑' n, taylor R n :=
            Summable.tsum_le_tsum (fun n => taylor_mono hSnn hA n)
              (taylor_summable hSnn) (taylor_summable hR0)
        _ = T := rfl
    calc
      (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ))
          ≤ (∑ r : Idx N → Fin 2, ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)) *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) :=
              harmonic_le_sqfree_mul_sq N
      _ = (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
              rw [sqfree_sum_eq_prod]
      _ ≤ T *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
              apply mul_le_mul_of_nonneg_right hA2
              positivity
      _ ≤ T * C := by
              apply mul_le_mul_of_nonneg_left hCsum
              exact hT_nonneg
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
    refine summable_of_sum_range_le (c := T * C) (fun n => by positivity) ?_
    intro n
    cases n with
    | zero => positivity
    | succ m =>
        have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
          ext i; simp; omega
        rw [hset, Finset.sum_insert]
        · simpa using hpart m
        · simp
  exact harmonic_not_summable hharm

/-- 原文的结论 r = +∞：全体质数倒数之和的部分和无界。 -/
theorem partial_sum_unbounded (B : ℝ) :
    ∃ s : Finset Nat.Primes, B < ∑ p ∈ s, (1 : ℝ) / (p : ℕ) := by
  by_contra h
  push_neg at h
  exact not_summable (summable_of_sum_le (fun p => by positivity) h)

end
end EulerPrimeRecip


open EulerPrimeRecip
#print axioms not_summable
#print axioms partial_sum_unbounded
