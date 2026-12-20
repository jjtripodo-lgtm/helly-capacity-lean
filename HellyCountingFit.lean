module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
@[expose] public section

namespace HellyCountingFit
open scoped BigOperators
variable {K : Type*} [Field K]
theorem lower_zero_kernel {s : ℕ} (A : Fin s → Fin s → K)
    (hd : ∀ i, A i i ≠ 0)
    (ht : ∀ i j : Fin s, i.val < j.val → A i j = 0)
    (z : Fin s → K) (hz : ∀ i, (∑ j, A i j * z j) = 0) : ∀ i, z i = 0 := by
  have h : ∀ (a : ℕ) (ha : a < s), z ⟨a, ha⟩ = 0 := by
    intro a
    induction a using Nat.strong_induction_on with
    | ind a ih =>
      intro ha
      let i : Fin s := ⟨a, ha⟩
      have hsum : (∑ j : Fin s, A i j * z j) = A i i * z i := by
        apply Finset.sum_eq_single i
        · intro j _ hj
          rcases lt_or_gt_of_ne (show j.val ≠ i.val from fun e => hj (Fin.ext e)) with hj' | hj'
          · rw [ih j.val hj' j.isLt, mul_zero]
          · rw [ht i j hj', zero_mul]
        · intro hnot
          exact (hnot (Finset.mem_univ i)).elim
      have hprod : A i i * z i = 0 := hsum.symm.trans (hz i)
      exact (mul_eq_zero.mp hprod).resolve_left (hd i)
  intro i
  exact h i.val i.isLt

theorem right_factor_injective {s r : ℕ}
    (U : Fin s → Fin r → K) (V : Fin r → Fin s → K)
    (hd : ∀ i, (∑ k, U i k * V k i) ≠ 0)
    (ht : ∀ i j : Fin s, i.val < j.val → (∑ k, U i k * V k j) = 0) :
    Function.Injective (fun z : Fin s → K => fun k : Fin r => ∑ j, V k j * z j) := by
  intro x y hxy
  let z : Fin s → K := fun j => x j - y j
  let A : Fin s → Fin s → K := fun i j => ∑ k, U i k * V k j
  have hv (k : Fin r) : (∑ j, V k j * z j) = 0 := by
    simp only [z, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (congrFun hxy k)
  have hz (i : Fin s) : (∑ j, A i j * z j) = 0 := by
    calc
      (∑ j, A i j * z j) = ∑ j : Fin s, ∑ k : Fin r, U i k * (V k j * z j) := by
        simp only [A, Finset.sum_mul, mul_assoc]
      _ = ∑ k : Fin r, ∑ j : Fin s, U i k * (V k j * z j) := Finset.sum_comm
      _ = 0 := by simp only [← Finset.mul_sum, hv, mul_zero, Finset.sum_const_zero]
  exact funext fun j => sub_eq_zero.mp (lower_zero_kernel A hd ht z hz j)

theorem triangular_fit_width_le [Fintype K] {s r : ℕ}
    (U : Fin s → Fin r → K) (V : Fin r → Fin s → K)
    (hd : ∀ i, (∑ k, U i k * V k i) ≠ 0)
    (ht : ∀ i j : Fin s, i.val < j.val → (∑ k, U i k * V k j) = 0) : s ≤ r := by
  have h := Fintype.card_le_of_injective _ (right_factor_injective U V hd ht)
  simp only [Fintype.card_fun, Fintype.card_fin] at h
  have hc : 1 < Fintype.card K := Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  by_contra! hlt
  exact (not_le_of_gt (Nat.pow_lt_pow_right hc hlt)) h
#print axioms lower_zero_kernel
#print axioms right_factor_injective
#print axioms triangular_fit_width_le
end HellyCountingFit
