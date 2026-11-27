/-
  按原文《关于全体质数的倒数之和的探索与证明》的思路形式化：质倒级数 r = +∞。

  与原文的对应（引号内为原文措辞）：
    · 调和级数发散：harmonic_not_summable。用作者本人的自比较式
      (1+1/2)+(1/3+1/4)+… > (1/2+1/2)+(1/4+1/4)+… ，"这个级数大于它本身"，故发散；
      严格化为「若收敛到 S，则配对级数与翻倍级数的和都仍是 S，而差项首项为 1/2」的 S>S 矛盾。
    · 分解为有平方/无平方两部分：oddVec（"挂单"的质因数）、evenVec（能"用 2 除"的部分）。
    · 无平方部分：sqfree_le_taylor，落到原文式 r/1! + r²/2! + r³/3! + ⋯，逐项落实
      "分母仅仅是为了排除重复考虑的情况……所以这个式子是过量的"。
    · 有平方部分：euler_series_summable，按原文裂项相消自证 1+1/4+1/9+… < 2。
    · "将这两个级数相乘……能得到调和级数除 1 以外的每一项而且还颇有盈余"：
      harmonic_le_sqfree_mul_sq，再在 not_summable 里把它接上两部分的上界。
    · 反证收尾："不妨设 k-1 ≤ r < k"；taylor_summable 按原文显式压尾巴
      r^{k-1}/(k-1)!·(1-(r/k)^∞)/(1-r/k) = r^{k-1}/(k-1)!·k/(k-r)。
    · 结论 r = +∞：partial_sum_unbounded。

  全程不用 exp / e，也不用比值判别法一类现成判敛法。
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
    simp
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

/-- 裂项相消：∑_{k<N} (1/(k+1) - 1/(k+2)) = 1 - 1/(N+1)。 -/
lemma euler_telescope (N : ℕ) :
    (∑ k ∈ Finset.range N, ((1 : ℝ) / ((k + 1 : ℕ) : ℝ) - (1 : ℝ) / ((k + 2 : ℕ) : ℝ))) =
      (1 : ℝ) - (1 : ℝ) / (N + 1 : ℕ) := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring

/-- 调和级数发散：原文里作者本人提的那条自比较证法。
    原文式 (1+1/2)+(1/3+1/4)+… > (1/2+1/2)+(1/4+1/4)+… 就是"这个级数大于它本身"，
    故只能是发散（条件收敛要靠正负相抵，这里项项为正）。
    严格化：假设收敛到 S，令 g k = f(k+1)。配对级数 L k = g(2k)+g(2k+1) 与翻倍级数
    R k = 2·g(2k+1) 都只是原级数各项的重排，故两者之和仍为 S；而逐项 g(2k+1) < g(2k)，
    差项 d = L − R 非负、首项 d 0 = 1/2。于是 Σd = S − S = 0，同时 Σd ≥ d 0 = 1/2，矛盾。
    不引用 Real.not_summable_one_div_natCast。 -/
lemma harmonic_not_summable :
    ¬ Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ)) := by
  intro hs
  let f : ℕ → ℝ := fun n => (1 : ℝ) / (n : ℝ)
  let S : ℝ := ∑' n : ℕ, f n
  let g : ℕ → ℝ := fun k => f (k + 1)
  have hg : Summable g := by
    dsimp [g]
    exact (summable_nat_add_iff 1).2 hs
  have hSg : (∑' k : ℕ, g k) = S := by
    have h := hs.sum_add_tsum_nat_add 1
    dsimp [S]
    -- ∑ i ∈ range 1, f i + ∑' i, f (i+1) = ∑' i, f i
    simpa [f, g] using h
  -- 子列可和
  have hg_even : Summable (fun k : ℕ => g (2 * k)) := by
    simpa [Function.comp_def] using
      (hg.comp_injective (i := fun k : ℕ => 2 * k) (by intro a b h; exact Nat.mul_left_cancel (by decide : 0 < 2) h))
  have hg_odd : Summable (fun k : ℕ => g (2 * k + 1)) := by
    simpa [Function.comp_def] using
      (hg.comp_injective (i := fun k : ℕ => 2 * k + 1) (by intro a b h; exact Nat.mul_left_cancel (by decide : 0 < 2) (Nat.add_right_cancel h)))
  -- 配对级数 L k = g(2k) + g(2k+1)，其和为 S
  let L : ℕ → ℝ := fun k => g (2 * k) + g (2 * k + 1)
  have hL : Summable L := hg_even.add hg_odd
  have hsumL : (∑' k : ℕ, L k) = S := by
    dsimp [L]
    rw [hg_even.tsum_add hg_odd]
    rw [tsum_even_add_odd hg_even hg_odd, hSg]
  -- 翻倍级数 R k = 2/(2k+2) = 1/(k+1) = g k，其和为 S
  let R : ℕ → ℝ := fun k => g (2 * k + 1) + g (2 * k + 1)
  have hReq : ∀ k : ℕ, R k = g k := by
    intro k
    dsimp [R, g, f]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h2k2 : ((2 * k + 1 + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hR : Summable R := by
    rw [show R = g by funext k; exact hReq k]
    exact hg
  have hsumR : (∑' k : ℕ, R k) = S := by
    rw [show R = g by funext k; exact hReq k]
    exact hSg
  -- 逐项严格大：g(2k+1) < g(2k)
  have hg_strict : ∀ k : ℕ, g (2 * k + 1) < g (2 * k) := by
    intro k
    dsimp [g, f]
    apply one_div_lt_one_div_of_lt
    · positivity
    · norm_num
  -- d k = L k - R k = g(2k) - g(2k+1) > 0，且 d 可和
  let d : ℕ → ℝ := fun k => L k - R k
  have hd : Summable d := hL.sub hR
  have hd_eq : ∀ k : ℕ, d k = g (2 * k) - g (2 * k + 1) := by
    intro k
    dsimp [d, L, R]
    ring
  have hd_nonneg : ∀ k : ℕ, 0 ≤ d k := by
    intro k
    rw [hd_eq k]
    exact sub_nonneg.mpr (le_of_lt (hg_strict k))
  have hd0 : 0 < d 0 := by
    rw [hd_eq 0]
    exact sub_pos.mpr (hg_strict 0)
  -- d 的和 = S - S = 0
  have hsumd : (∑' k : ℕ, d k) = 0 := by
    rw [show d = fun k => L k - R k by rfl]
    rw [hL.tsum_sub hR, hsumL, hsumR]
    ring
  -- 但 sum_le_tsum 于单点 {0} 给出 d 0 ≤ ∑' d，矛盾
  have hle : d 0 ≤ ∑' k : ℕ, d k := by
    simpa using (hd.sum_le_tsum {0} (by intro i hi; simp only [Finset.mem_singleton] at hi; exact hd_nonneg i))
  rw [hsumd] at hle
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
        (1 : ℝ) - (1 : ℝ) / (N + 1 : ℕ) := euler_telescope N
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

/-- 原文第 12 段的截断：k-1 ≤ r < k 时，n ≥ k 的项被 (r/k)^(n-k) 压缩。
    （严格性 r < k 本身只在 taylor_summable 里用来保证 r/k < 1，故不作本引理的假设。） -/
lemma taylor_geom_bound {x : ℝ} (hx : 0 ≤ x) {k : ℕ} (hk : 1 ≤ k) :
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
            _ = x / (k : ℝ) := by rw [div_eq_mul_one_div]; ring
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
        have hjb := taylor_geom_bound (k := k) hx hk1 (k + j) (by omega)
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

/-- 二项式两项下界（s, t ≥ 0）：s^{n+1} + (n+1)·s^n·t ≤ (s+t)^{n+1}。
    这是"分母仅仅是为了排除重复考虑的情况"那步的算术内核。直接对 n 归纳：
    递推步的差分恰为 n·s^n·t² ≥ 0，不必除以 s，故没有 s = 0 的分支。 -/
lemma add_pow_lower (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∀ n : ℕ, s^(n+1) + ((n+1 : ℕ) : ℝ) * s^n * t ≤ (s+t)^(n+1) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have hst : 0 ≤ s + t := add_nonneg hs ht
      have hfirst :
          s^(n+1+1) + ((n+1+1 : ℕ) : ℝ) * s^(n+1) * t
            ≤ (s+t) * (s^(n+1) + ((n+1 : ℕ) : ℝ) * s^n * t) := by
        have hdiff :
            (s + t) * (s^(n+1) + ((n+1 : ℕ) : ℝ) * s^n * t)
              - (s^(n+1+1) + ((n+1+1 : ℕ) : ℝ) * s^(n+1) * t)
              = ((n+1 : ℕ) : ℝ) * s^n * t^2 := by
          rw [show s^(n+1+1) = s^(n+1) * s by rw [pow_succ]]
          rw [show s^(n+1) = s^n * s by rw [pow_succ]]
          push_cast
          ring
        have hnonneg : 0 ≤ ((n+1 : ℕ) : ℝ) * s^n * t^2 := by positivity
        nlinarith
      calc
        s^(n+1+1) + ((n+1+1 : ℕ) : ℝ) * s^(n+1) * t
            ≤ (s+t) * (s^(n+1) + ((n+1 : ℕ) : ℝ) * s^n * t) := hfirst
        _ ≤ (s+t) * (s+t)^(n+1) := mul_le_mul_of_nonneg_left ih hst
        _ = (s+t)^(n+1+1) := by
            rw [show n+1+1 = (n+1)+1 by omega, pow_succ]
            ring

/-- 逐项不等式：把 (1+t) 乘在第 k 阶项上，正好装进第 k+1 阶的分母里。 -/
lemma term_factorial_le (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (k : ℕ) :
    s^(k+1) / ((k+1).factorial : ℝ) + t * (s^k / (k.factorial : ℝ))
      ≤ (s+t)^(k+1) / ((k+1).factorial : ℝ) := by
  have hlow := add_pow_lower s t hs ht k
  have hfac : ((k+1).factorial : ℝ) = ((k+1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hfacpos : 0 < ((k+1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k+1)
  have hscaled := div_le_div_of_nonneg_right hlow (le_of_lt hfacpos)
  calc
    s^(k+1) / ((k+1).factorial : ℝ) + t * (s^k / (k.factorial : ℝ))
        = (s^(k+1) + ((k+1 : ℕ) : ℝ) * s^k * t) / ((k+1).factorial : ℝ) := by
            rw [hfac]
            field_simp
    _ ≤ (s+t)^(k+1) / ((k+1).factorial : ℝ) := hscaled

/-- "过量"的归纳步：(1+t) 乘上 Σ_{n≤m} s^n/n!，仍不超过 Σ_{n≤m+1} (s+t)^n/n!。
    逐项用 term_factorial_le，第 0 项 s^0/0! = 1 单独留下。 -/
lemma one_add_mul_sum_le (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (m : ℕ) :
    (1 + t) * (∑ n ∈ Finset.range (m+1), s^n / (n.factorial : ℝ)) ≤
      ∑ n ∈ Finset.range (m+2), (s+t)^n / (n.factorial : ℝ) := by
  let f : ℕ → ℝ := fun n => s^n / (n.factorial : ℝ)
  let g : ℕ → ℝ := fun n => (s+t)^n / (n.factorial : ℝ)
  have hfnonneg : ∀ n, 0 ≤ f n := fun n => div_nonneg (pow_nonneg hs n) (by positivity)
  have hshift : (∑ n ∈ Finset.range (m+1), f n) = (∑ n ∈ Finset.range m, f (n+1)) + 1 := by
    rw [Finset.sum_range_succ']
    simp [f]
  have hterm : ∀ n, f (n+1) + t * f n ≤ g (n+1) := by
    intro n
    dsimp [f, g]
    exact term_factorial_le s t hs ht n
  calc
    (1 + t) * (∑ n ∈ Finset.range (m+1), s^n / (n.factorial : ℝ))
        = (1 + t) * (∑ n ∈ Finset.range (m+1), f n) := by rfl
    _ = (∑ n ∈ Finset.range (m+1), f n) + t * (∑ n ∈ Finset.range (m+1), f n) := by ring
    _ = (∑ n ∈ Finset.range (m+1), f n) + (∑ n ∈ Finset.range (m+1), t * f n) := by
            rw [Finset.mul_sum]
    _ = 1 + (∑ n ∈ Finset.range m, f (n+1)) + (∑ n ∈ Finset.range (m+1), t * f n) := by
            rw [hshift]
            ring
    _ ≤ 1 + (∑ n ∈ Finset.range (m+1), f (n+1)) + (∑ n ∈ Finset.range (m+1), t * f n) := by
            have hle : (∑ n ∈ Finset.range m, f (n+1)) ≤ (∑ n ∈ Finset.range (m+1), f (n+1)) := by
              rw [Finset.sum_range_succ]
              exact le_add_of_nonneg_right (hfnonneg (m+1))
            linarith
    _ = 1 + (∑ n ∈ Finset.range (m+1), (f (n+1) + t * f n)) := by
            rw [Finset.sum_add_distrib]
            ring
    _ ≤ 1 + (∑ n ∈ Finset.range (m+1), g (n+1)) := by
            simpa [add_comm] using
              (add_le_add_left (Finset.sum_le_sum (fun n hn => hterm n)) 1)
    _ = ∑ n ∈ Finset.range (m+2), (s+t)^n / (n.factorial : ℝ) := by
            rw [Finset.sum_range_succ' g (m+1)]
            simp [g]
            ring

/-- 无平方部分的展开：∏(1+x_i) 展开后是各阶 squarefree 积之和，被 n! 稀释，
    故压在 Σ_n (Σx)^n/n! 之下——"被加上了小于 1 的系数，于是不能再用了，
    所以这个式子是过量的"。归纳步即 one_add_mul_sum_le。 -/
lemma prod_one_add_le_sum_pow_div_factorial {α : Type*} [DecidableEq α]
    (S : Finset α) (x : α → ℝ) (hx : ∀ a ∈ S, 0 ≤ x a) :
    (∏ a ∈ S, (1 + x a)) ≤
      ∑ n ∈ Finset.range (S.card + 1), (∑ a ∈ S, x a) ^ n / (n.factorial : ℝ) := by
  classical
  revert hx
  induction S using Finset.induction_on with
  | empty =>
      intro hx
      norm_num
  | @insert a S ha ih =>
      intro hx
      have hxa : 0 ≤ x a := hx a (by simp [ha])
      have hxS : ∀ b ∈ S, 0 ≤ x b := fun b hb => hx b (by simp [hb])
      have hs_nonneg : 0 ≤ ∑ b ∈ S, x b := Finset.sum_nonneg hxS
      let s := ∑ b ∈ S, x b
      have hsum_insert : (∑ b ∈ insert a S, x b) = s + x a := by
        simp [s, Finset.sum_insert ha, add_comm]
      have hcard : (insert a S).card = S.card + 1 := by simp [ha]
      calc
        (∏ b ∈ insert a S, (1 + x b))
            = (1 + x a) * (∏ b ∈ S, (1 + x b)) := by rw [Finset.prod_insert ha]
        _ ≤ (1 + x a) * (∑ n ∈ Finset.range (S.card+1), s^n / (n.factorial : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (ih hxS) (by linarith)
        _ ≤ ∑ n ∈ Finset.range (S.card+2), (s + x a)^n / (n.factorial : ℝ) := by
              exact one_add_mul_sum_le s (x a) hs_nonneg hxa S.card
        _ = ∑ n ∈ Finset.range ((insert a S).card + 1),
              (∑ b ∈ insert a S, x b)^n / (n.factorial : ℝ) := by
              rw [hcard, hsum_insert]

/-- 无平方部分（即 ∏(1+1/p)）"过量地压在" r/1! + r²/2! + r³/3! + ⋯ 之下。 -/
lemma sqfree_le_taylor (N : ℕ) :
    (∏ p : Idx N, (1 + (1 : ℝ) / (p : ℕ))) ≤
      ∑' n, taylor (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) n := by
  have hx : ∀ p : Idx N, (0 : ℝ) ≤ (1 : ℝ) / (p : ℕ) := fun p => by positivity
  have hX : (0 : ℝ) ≤ ∑ p : Idx N, (1 : ℝ) / (p : ℕ) := Finset.sum_nonneg (fun p _ => hx p)
  have hfin := prod_one_add_le_sum_pow_div_factorial (Finset.univ : Finset (Idx N))
    (fun p : Idx N => (1 : ℝ) / (p : ℕ)) (fun p _ => hx p)
  have htail : (∑ n ∈ Finset.range ((Finset.univ : Finset (Idx N)).card + 1),
        (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) ^ n / (n.factorial : ℝ)) ≤
      ∑' n, taylor (∑ p : Idx N, (1 : ℝ) / (p : ℕ)) n := by
    have hs := taylor_summable hX
    simpa [taylor] using
      hs.sum_le_tsum (Finset.range ((Finset.univ : Finset (Idx N)).card + 1))
        (fun n _ => taylor_nonneg hX n)
  simpa using le_trans hfin htail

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
  have hT_nonneg : 0 ≤ T := by
    dsimp [T]
    exact tsum_nonneg (fun n => taylor_nonneg hR0 n)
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
  simp only [not_exists, not_lt] at h
  exact not_summable (summable_of_sum_le (fun p => by positivity) h)

end
end EulerPrimeRecip
