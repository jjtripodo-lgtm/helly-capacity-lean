module
public import HellyClutterMinimalCover
public import HellyPrescribedFunctionCount
@[expose] public section


namespace HellyClutterArbitraryQuota

open HellyProtectedPrune

theorem card_typeWords {k M : ℕ} (q : Fin k → ℕ) (hM : (∑ i, q i) = M) :
    (TypeWords (M := M) q).card = M.factorial / (∏ i, (q i).factorial) := by
  classical
  have hf (a : Fin M → Fin k) :
      a ∈ TypeWords q ↔ ∀ i : Fin k, Nat.card {t : Fin M // a t = i} = q i := by
    simp only [TypeWords, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold HasType
    constructor <;> intro ha i <;>
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using ha i
  have e : {a : Fin M → Fin k // a ∈ TypeWords q} ≃
      HellyPrescribedFunctionCount.Prescribed (Fin M) q :=
    Equiv.subtypeEquivRight hf
  have hN : Nat.card (Fin M) = ∑ i, q i := by simpa using hM.symm
  have h := (Nat.card_congr e).trans (HellyPrescribedFunctionCount.card_prescribed_of_total hN)
  simpa only [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin] using h

theorem safe_column_multinomial_completion
    {X Y : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : X → Y → Prop} {k M : ℕ} (hK : ClutterReduced K)
    (T : LowerTriangular K k) (q : Fin k → ℕ) (hM : (∑ i, q i) = M) :
    ∃ D : Finset (Fin M → Y),
      Covers (TensorPow K M) D ∧
      (∀ B : Finset (Fin M → Y), B ⊂ D → ¬ Covers (TensorPow K M) B) ∧
      (∀ a, HasType q a → (fun t => T.c (a t)) ∈ D) ∧
      M.factorial / (∏ i, (q i).factorial) ≤ D.card := by
  obtain ⟨D, hcov, hmin, hprot, hsize⟩ := exists_minimal_cover_retaining_type hK T q hM
  exact ⟨D, hcov, hmin, hprot, (card_typeWords q hM) ▸ hsize⟩

#print axioms card_typeWords
#print axioms safe_column_multinomial_completion

end HellyClutterArbitraryQuota
