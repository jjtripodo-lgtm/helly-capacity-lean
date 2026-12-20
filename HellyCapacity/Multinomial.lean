module
public import HellyCapacity.Theorem1
@[expose] public section




open Finset Nat

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace HellyCapacity

theorem cnt_cons {M k : ℕ} (i : Fin k) (a : Fin M → Fin k) (j : Fin k) :
    cnt (Fin.cons i a : Fin (M + 1) → Fin k) j = (if i = j then 1 else 0) + cnt a j := by
  simp only [cnt, card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem card_balancedWords_succ {M k : ℕ} (m : Fin k → ℕ) :
    (balancedWords (M + 1) m).card =
      ∑ i, if 0 < m i then (balancedWords M (Function.update m i (m i - 1))).card else 0 := by
  rw [balancedWords, card_filter]
  rw [← Fintype.sum_equiv (Fin.consEquiv fun _ => Fin k) _ _ (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fin.consEquiv_apply, cnt_cons]
  split_ifs with hm
  · rw [balancedWords, card_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 1
    apply propext
    refine forall_congr' fun j => ?_
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, Function.update_self]
      omega
    · simp only [hij, ite_false, zero_add, Function.update_of_ne (Ne.symm hij)]
  · refine Finset.sum_eq_zero fun a _ => ?_
    simp only [ite_eq_right_iff]
    intro h
    have := h i
    simp only [ite_true] at this
    omega

theorem prod_factorial_update {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hi : 0 < m i) :
    ∏ j, (m j)! = m i * ∏ j, (Function.update m i (m i - 1) j)! := by
  rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i),
    Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ i) (fun j => (Function.update m i (m i - 1) j)!)]
  simp only [Function.update_self]
  have hrest : ∏ x ∈ univ \ {i}, (Function.update m i (m i - 1) x)! =
      ∏ j ∈ univ \ {i}, (m j)! :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (by simpa using hj)]
  rw [hrest, ← mul_assoc, Nat.mul_factorial_pred hi.ne']

theorem sum_update_pred {k : ℕ} (m : Fin k → ℕ) (i : Fin k) (hi : 0 < m i) :
    ∑ j, Function.update m i (m i - 1) j + 1 = ∑ j, m j := by
  rw [Finset.sum_update_of_mem (mem_univ i), Finset.sum_eq_add_sum_sdiff_singleton_of_mem (mem_univ i)]
  omega

theorem card_balancedWords_mul_prod (M : ℕ) :
    ∀ {k : ℕ} (m : Fin k → ℕ), ∑ i, m i = M →
      (balancedWords M m).card * ∏ i, (m i)! = M ! := by
  induction M with
  | zero =>
    intro k m hm
    have hm0 : ∀ i, m i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hm) i (mem_univ i)
    have : balancedWords 0 m = univ := by
      ext a
      simp only [balancedWords, mem_filter, mem_univ, true_and, iff_true]
      intro i
      rw [hm0 i, cnt]
      simp
    simp [this, hm0]
  | succ M ih =>
    intro k m hm
    rw [card_balancedWords_succ, Finset.sum_mul]
    calc ∑ i, (if 0 < m i then (balancedWords M (Function.update m i (m i - 1))).card else 0)
            * ∏ j, (m j)!
        = ∑ i, m i * M ! := by
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs with hi
          · rw [prod_factorial_update m i hi, mul_left_comm,
              ih _ (by have := sum_update_pred m i hi; omega)]
          · have : m i = 0 := by omega
            simp [this]
      _ = (M + 1)! := by rw [← Finset.sum_mul, hm, Nat.factorial_succ]

/-- The balanced family has `M! / (m_1! ⋯ m_k!)` members. -/
theorem card_balancedWords {k : ℕ} (m : Fin k → ℕ) :
    (balancedWords (∑ i, m i) m).card = Nat.multinomial univ m := by
  have h1 := card_balancedWords_mul_prod (∑ i, m i) m rfl
  have h2 := Nat.multinomial_spec univ m
  have hpos : 0 < ∏ i, (m i)! := Finset.prod_pos fun i _ => Nat.factorial_pos _
  rw [← h2, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left hpos h1

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Lemma 1.1 (paper form).**  Let `R` be clutter-reduced and `(r_i, c_i)_{i<k}` a
lower-triangular template.  For multiplicities `m_1, …, m_k` with `M = ∑ m_i`,
`h_M(R) ≥ M! / (m_1! ⋯ m_k!)`.  (The paper assumes `m_i ≥ 1`; this is not needed.) -/
theorem lemma_1_1 {R : α → β → Prop} (hR : ClutterReduced R) {k : ℕ} {r : Fin k → α}
    {c : Fin k → β} (hT : IsLowerTriangular R r c) (m : Fin k → ℕ) :
    (∑ i, m i)! / ∏ i, (m i)! ≤ hNum (tensorPow R (∑ i, m i)) := by
  have := card_balancedWords_le_hNum hR hT (∑ i, m i) m
  rw [card_balancedWords] at this
  exact this

variable {X Y : Type*} [Fintype X] [Fintype Y] {K : X → Y → Prop}

theorem hN_mul_pow_le (K : X → Y → Prop) (N r : ℕ) : hN K N * hN K 1 ^ r ≤ hN K (N + r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    calc hN K N * hN K 1 ^ (r + 1) = hN K N * hN K 1 ^ r * hN K 1 := by ring
      _ ≤ hN K (N + r) * hN K 1 := Nat.mul_le_mul_right _ ih
      _ ≤ hN K (N + r + 1) := hN_mul_le_add K _ _

/-- **Theorem 1, quantitative part.**  If `K` is clutter-reduced with no empty row and
`K^{⊗L}` contains a lower-triangular template of size `k`, then for every `m` and `r`,
`h_{Lkm+r}(K) ≥ (km)!/(m!)^k · h_1(K)^r` and `(km+1)^k · h_{Lkm+r}(K) ≥ k^{km} · h_1(K)^r`
(the latter is the paper's `h_{Lkm+r}(K) ≥ k^{km}/(km+1)^k · h_1(K)^r`, cleared of
denominators).  The paper's middle inequality `(km)!/(m!)^k ≥ k^{km}/(km+1)^k` is not used. -/
theorem theorem_1_quantitative (hK0 : NoEmptyRow K) (hK : ClutterReduced K) {L k : ℕ}
    {rr : Fin k → (Fin L → X)} {cc : Fin k → (Fin L → Y)}
    (hT : IsLowerTriangular (tensorPow K L) rr cc) (m r : ℕ) :
    (k * m)! / (m !) ^ k * hN K 1 ^ r ≤ hN K (L * k * m + r) ∧
    k ^ (k * m) * hN K 1 ^ r ≤ (k * m + 1) ^ k * hN K (L * k * m + r) := by
  have hcr := clutterReduced_tensorPow K hK0 hK L
  have hsum : ∑ _i : Fin k, m = k * m := by simp
  have hprod : ∏ _i : Fin k, (m !) = (m !) ^ k := by simp
  have hidx : (k * m) * L = L * k * m := by ring
  have h1 := lemma_1_1 hcr hT (fun _ => m)
  rw [hsum, hprod, hNum_tensorPow_tensorPow, hidx] at h1
  have h2 := pow_le_mul_hN_of_template hK0 hK hT (k * m)
  rw [hidx] at h2
  have h3 := hN_mul_pow_le K (L * k * m) r
  refine ⟨(Nat.mul_le_mul_right _ h1).trans h3, ?_⟩
  calc k ^ (k * m) * hN K 1 ^ r ≤ (k * m + 1) ^ k * hN K (L * k * m) * hN K 1 ^ r :=
        Nat.mul_le_mul_right _ h2
    _ = (k * m + 1) ^ k * (hN K (L * k * m) * hN K 1 ^ r) := by ring
    _ ≤ (k * m + 1) ^ k * hN K (L * k * m + r) := Nat.mul_le_mul_left _ h3

end HellyCapacity
