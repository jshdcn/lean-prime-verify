/-
  用原文（欧拉）的方法证明全体质数倒数之和发散：不引用
  Nat.Primes.not_summable_one_div 的结论，而是严格实现原文
  第 9-12 段「调和级数 ≤ (无平方部分)·(平方部分)」。

  仅用现成定理作工具（都不是「质倒级数发散」本身）：
    Nat.prod_factorization_pow_eq_self / dvd_of_factorization_pos /
      factorization_lt / factorization_eq_zero_of_lt / eq_of_factorization_eq
    Real.summable_one_div_nat_pow, Real.not_summable_one_div_natCast
    Real.prod_one_add_le_exp_sum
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

/-- 指数向量：素数 p≤N 处取 m 的 p-进指数，截到 [0,N]。
    截断使其成为全函数（任意 m），在 1≤m≤N 上取值不变。 -/
def expVec (N m : ℕ) (p : Idx N) : Fin (N+1) :=
  ⟨min (m.factorization (p : ℕ)) N, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

lemma expVec_apply (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) (p : Idx N) :
    (expVec N m p : ℕ) = m.factorization (p : ℕ) := by
  change min (m.factorization (p : ℕ)) N = m.factorization (p : ℕ)
  apply Nat.min_eq_left
  have hm0 : m ≠ 0 := by omega
  have hlt : m.factorization (p : ℕ) < m := Nat.factorization_lt (p : ℕ) hm0
  omega

lemma expVec_inj (N : ℕ) : Set.InjOn (expVec N) (↑(Finset.Icc 1 N) : Set ℕ) := by
  intro m hm m' hm' heq
  have hmI := Finset.mem_Icc.mp hm
  have hm'I := Finset.mem_Icc.mp hm'
  have hm0 : m ≠ 0 := by omega
  have hm'0 : m' ≠ 0 := by omega
  apply Nat.eq_of_factorization_eq hm0 hm'0
  intro p
  by_cases hpprime : p.Prime
  · by_cases hpS : p ∈ (Finset.range (N+1)).filter Nat.Prime
    · have h := congrArg Fin.val (congrFun heq (⟨p, hpS⟩ : Idx N))
      rw [expVec_apply N m hmI.1 hmI.2 ⟨p, hpS⟩,
          expVec_apply N m' hm'I.1 hm'I.2 ⟨p, hpS⟩] at h
      exact h
    · have hpgtN : N < p := by
        by_contra hle
        exact hpS (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpprime⟩)
      rw [Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hmI.2 hpgtN),
          Nat.factorization_eq_zero_of_lt (lt_of_le_of_lt hm'I.2 hpgtN)]
  · rw [(Nat.factorization_eq_zero_iff m p).2 (Or.inl hpprime),
        (Nat.factorization_eq_zero_iff m' p).2 (Or.inl hpprime)]

/-- 核心不等式（有限截断）：
    ∑_{m=1}^N 1/m ≤ ∑_g ∏_{p≤N} (1/p)^{g(p)}，
    g 遍历所有指数向量 Idx N → Fin(N+1)。 -/
lemma harmonic_le_expvec_sum (N : ℕ) :
    (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ)) ≤
      ∏ p : Idx N, (∑ k : Fin (N+1), ((1 : ℝ) / (p : ℕ)) ^ (k : ℕ)) := by
  let G : (Idx N → Fin (N+1)) → ℝ :=
    fun g => ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ ((g p : Fin (N+1)) : ℕ)
  have hleft : (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ)) =
      ∑ m ∈ Finset.Icc 1 N, G (expVec N m) := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hm0 : m ≠ 0 := by omega
    dsimp [G]
    have hmin : ∀ p : Idx N, (expVec N m p : ℕ) = m.factorization (p : ℕ) :=
      fun p => expVec_apply N m hmI.1 hmI.2 p
    simp_rw [hmin]
    simp_rw [one_div, inv_pow]
    rw [Finset.prod_inv_distrib]
    congr 1
    -- support ⊆ S
    have hsupp : m.factorization.support ⊆ (Finset.range (N+1)).filter Nat.Prime := by
      intro p hp
      have hpp : p.Prime := by
        by_contra hnp
        have hz : m.factorization p = 0 := (Nat.factorization_eq_zero_iff m p).2 (Or.inl hnp)
        exact (Finsupp.mem_support_iff.mp hp) hz
      have hpdvd : p ∣ m := Nat.dvd_of_factorization_pos (Finsupp.mem_support_iff.mp hp)
      have hple : p ≤ m := Nat.le_of_dvd (by omega) hpdvd
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpp⟩
    -- ℕ 层面：m = ∏_{p≤N 素数} p^{v_p(m)}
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
    -- 目标为 attach 形式；先用 prod_attach 化为 finset 形式再 cast
    rw [Finset.prod_attach ((Finset.range (N+1)).filter Nat.Prime) (fun p : ℕ => (p : ℝ) ^ m.factorization p)]
    exact_mod_cast hnat
  rw [hleft]
  have himage : Finset.image (expVec N) (Finset.Icc 1 N) ⊆ (Finset.univ : Finset (Idx N → Fin (N+1))) := by simp
  have hnonneg : ∀ g ∈ (Finset.univ : Finset (Idx N → Fin (N+1))),
      g ∉ Finset.image (expVec N) (Finset.Icc 1 N) → 0 ≤ G g := by
    intro g hg1 hg2
    dsimp [G]
    exact Finset.prod_nonneg fun p hp => pow_nonneg (by positivity) _
  calc
    (∑ m ∈ Finset.Icc 1 N, G (expVec N m))
        = ∑ g ∈ Finset.image (expVec N) (Finset.Icc 1 N), G g := by
            rw [Finset.sum_image]
            exact expVec_inj N
    _ ≤ ∑ g ∈ (Finset.univ : Finset (Idx N → Fin (N+1))), G g :=
            Finset.sum_le_sum_of_subset_of_nonneg himage hnonneg
    _ = ∑ g : (Idx N → Fin (N+1)), G g := by simp
    _ = ∏ p : Idx N, ∑ k : Fin (N+1), ((1 : ℝ) / (p : ℕ)) ^ (k : ℕ) := by
            dsimp [G]
            exact (Fintype.prod_sum (fun p : Idx N => fun k : Fin (N+1) => ((1 : ℝ) / (p : ℕ)) ^ (k : ℕ))).symm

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

/-- 原文第 10 段：无平方部分 = ∏_{p≤N}(1 + 1/p)。
    因为对每个素数，指数 r(p)∈{0,1}，局部和 = 1 + 1/p。 -/
lemma sqfree_sum_eq_prod (N : ℕ) :
    (∑ r : Idx N → Fin 2, ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)) =
      ∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ)) := by
  rw [← Fintype.prod_sum (fun p : Idx N => fun k : Fin 2 => ((1 : ℝ) / (p : ℕ)) ^ (k : ℕ))]
  apply Finset.prod_congr rfl
  intro p hp
  simp [Fin.sum_univ_two]

/-- 原文第 10 段：∏_{p≤N}(1+1/p) ≤ exp(∑_{p≤N} 1/p)。
    用 1 + x ≤ exp x 逐项，再用 exp 把乘积收拢。 -/
lemma sqfree_prod_le_exp (N : ℕ) :
    (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) ≤
      Real.exp (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) := by
  rw [Real.exp_sum]
  gcongr with p hp
  have h := Real.add_one_le_exp ((1 : ℝ) / (p : ℕ))
  linarith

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
    (Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num)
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

/-- 原文第 12 段反证收尾：若质倒级数在 ℝ 中可和，则调和级数部分和有界，
    从而调和级数可和，与调和级数发散矛盾。故质倒级数不可和。
    全程用原文「无平方部分 × 平方部分」方法，未引用现成质倒发散定理。 -/
theorem not_summable : ¬ Summable (fun p : Nat.Primes => (1 : ℝ) / (p : ℕ)) := by
  intro hsum
  let R : ℝ := ∑' p : Nat.Primes, (1 : ℝ) / (p : ℕ)
  let C : ℝ := ∑' b : ℕ, (1 : ℝ) / (b : ℝ) ^ 2
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    positivity
  have hpart : ∀ N : ℕ, (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ)) ≤ Real.exp R * C := by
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
    calc
      (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℕ))
          ≤ (∑ r : Idx N → Fin 2, ∏ p : Idx N, ((1 : ℝ) / (p : ℕ)) ^ (r p : ℕ)) *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) :=
              harmonic_le_sqfree_mul_sq N
      _ = (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
              rw [sqfree_sum_eq_prod]
      _ ≤ Real.exp (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) *
            (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
              gcongr
              exact sqfree_prod_le_exp N
      _ ≤ Real.exp R * (∑ q : Idx N → Fin (N+1), ∏ p : Idx N, (((1 : ℝ) / (p : ℕ)) ^ 2) ^ (q p : ℕ)) := by
              apply mul_le_mul_of_nonneg_right
              · exact Real.exp_le_exp.mpr hA
              · positivity
      _ ≤ Real.exp R * C := by
              apply mul_le_mul_of_nonneg_left
              · exact hCsum
              · positivity
  have hharm : Summable (fun n : ℕ => (1 : ℝ) / (n : ℕ)) := by
    refine summable_of_sum_range_le (c := Real.exp R * C) (fun n => by positivity) ?_
    intro n
    cases n with
    | zero => positivity
    | succ m =>
        have hset : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
          ext i; simp; omega
        rw [hset, Finset.sum_insert]
        · simpa using hpart m
        · simp
  exact Real.not_summable_one_div_natCast hharm

end
end EulerPrimeRecip


open EulerPrimeRecip
#print axioms not_summable
