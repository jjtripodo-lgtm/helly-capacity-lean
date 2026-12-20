module
public import HellyClutterArbitraryQuota
public import HellyProtectedPrune
public import Mathlib.Data.Fintype.Pi
@[expose] public section


namespace HellyClutterArbitraryQuota

open HellyProtectedPrune

lemma LowerTriangular.c_injective {X Y : Type*} {K : X → Y → Prop} {k : ℕ}
    (T : LowerTriangular K k) : Function.Injective T.c := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hkj : K (T.r i) (T.c j) := by rw [← hij]; exact T.diag i
    exact Nat.not_le_of_gt hlt (T.lower i j hkj)
  · have hki : K (T.r j) (T.c i) := by rw [hij]; exact T.diag j
    exact Nat.not_le_of_gt hgt (T.lower j i hki)

attribute [local instance] Classical.propDecidable

noncomputable def TypeWords {k M : ℕ} (q : Fin k → ℕ) : Finset (Fin M → Fin k) :=
  Finset.univ.filter (HasType q)

theorem exists_minimal_cover_retaining_type
    {X Y : Type*} [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {K : X → Y → Prop} {k M : ℕ} (hK : ClutterReduced K)
    (T : LowerTriangular K k) (q : Fin k → ℕ) (hM : (∑ i, q i) = M) :
    ∃ D : Finset (Fin M → Y),
      Covers (TensorPow K M) D ∧
      (∀ B : Finset (Fin M → Y), B ⊂ D → ¬ Covers (TensorPow K M) B) ∧
      (∀ a, HasType q a → (fun t => T.c (a t)) ∈ D) ∧
      (TypeWords (M := M) q).card ≤ D.card := by
  let col (a : Fin M → Fin k) : Fin M → Y := fun t => T.c (a t)
  let row (a : Fin M → Fin k) : Fin M → X := fun t => T.r (a t)
  let P := (TypeWords (M := M) q).image col
  let S := (Finset.univ : Finset (Fin M → Y)).filter
    (fun y => ∀ a : Fin M → Fin k, HasType q a → ¬ TensorPow K M (row a) y)
  have hp_member (a : Fin M → Fin k) (ha : HasType q a) : col a ∈ P :=
    Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hcover : Covers (TensorPow K M) (P ∪ S) := by
    intro x
    rcases pigeonhole_safe_column_of_type hK T q hM x with ⟨a, ha, hax⟩ | ⟨y, hxy, hsafe⟩
    · exact ⟨col a, Finset.mem_union_left _ (hp_member a ha), hax⟩
    · exact ⟨y, Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hsafe⟩), hxy⟩
  have hpriv : ∀ c ∈ P, PrivateIn (TensorPow K M) (P ∪ S) c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hc
    have hat : HasType q a := (Finset.mem_filter.mp ha).2
    refine ⟨row a, fun t => T.diag (a t), ?_⟩
    intro y hy hxy
    rcases Finset.mem_union.mp hy with hp | hs
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
      have hba := same_type_private T q hat (Finset.mem_filter.mp hb).2 hxy
      exact congrArg col hba.symm
    · exact False.elim ((Finset.mem_filter.mp hs).2 a hat hxy)
  obtain ⟨D, _, hPD, hcov, _, hmin⟩ :=
    exists_minimal_subcover_retaining (TensorPow K M) (P ∪ S) P hcover hpriv
  have hcol : Function.Injective col := by
    intro a b hab
    funext t
    exact T.c_injective (congrFun hab t)
  refine ⟨D, hcov, hmin, fun a ha => hPD (hp_member a ha), ?_⟩
  have hP : P.card = (TypeWords (M := M) q).card :=
    Finset.card_image_of_injective _ hcol
  rw [← hP]
  exact Finset.card_le_card hPD

#print axioms exists_minimal_cover_retaining_type

end HellyClutterArbitraryQuota
