module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section


namespace HellyClutterArbitraryQuota

variable {X Y : Type*} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

/-- A finite Boolean relation `K : X → Y → Prop` is clutter-reduced if every row
is nonempty and no row neighborhood is contained in another row's neighborhood. -/
def ClutterReduced (K : X → Y → Prop) : Prop :=
  (∀ x, ∃ y, K x y) ∧
  (∀ x x', x ≠ x' → ∃ y, K x y ∧ ¬ K x' y)

/-- Tensor power relation on `Fin M → X` and `Fin M → Y`. -/
def TensorPow (K : X → Y → Prop) (M : ℕ) (x : Fin M → X) (y : Fin M → Y) : Prop :=
  ∀ t : Fin M, K (x t) (y t)

/-- A lower-triangular template of size `k` in `K`. -/
structure LowerTriangular (K : X → Y → Prop) (k : ℕ) where
  r : Fin k → X
  c : Fin k → Y
  diag : ∀ i, K (r i) (c i)
  lower : ∀ i j : Fin k, K (r i) (c j) → j.val ≤ i.val

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
lemma LowerTriangular.r_injective {K : X → Y → Prop} {k : ℕ}
    (T : LowerTriangular K k) : Function.Injective T.r := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hkj : K (T.r i) (T.c j) := by rw [hij]; exact T.diag j
    exact Nat.not_le_of_gt hlt (T.lower i j hkj)
  · have hki : K (T.r j) (T.c i) := by rw [← hij]; exact T.diag i
    exact Nat.not_le_of_gt hgt (T.lower j i hki)

/-- Type-class words of length M with prescribed label quotas. -/
def HasType {k M : ℕ} (q : Fin k → ℕ) (a : Fin M → Fin k) : Prop :=
  ∀ i : Fin k, (Finset.univ.filter fun t => a t = i).card = q i

omit [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y] in
/-- Step 1 (Privacy within balanced words): if `r(a) ~ c(b)` for balanced `a, b`, then `a = b`. -/
theorem same_type_private {K : X → Y → Prop} {k M : ℕ}
    (T : LowerTriangular K k) (q : Fin k → ℕ)
    {a b : Fin M → Fin k} (ha : HasType q a) (hb : HasType q b)
    (hinc : TensorPow K M (fun t => T.r (a t)) (fun t => T.c (b t))) :
    a = b := by
  have hle : ∀ t : Fin M, (b t).val ≤ (a t).val := fun t => T.lower (a t) (b t) (hinc t)
  have hsum : ∀ w : Fin M → Fin k, HasType q w →
      ∑ t : Fin M, (w t).val = ∑ i : Fin k, q i * i.val := by
    intro w hw
    classical
    calc ∑ t : Fin M, (w t).val
        = ∑ i : Fin k, ∑ t ∈ Finset.univ.filter (fun t => w t = i), (w t).val := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := w) (t := Finset.univ) (by simp)]
      _ = ∑ i : Fin k, ∑ _t ∈ Finset.univ.filter (fun t => w t = i), i.val := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t ht => ?_
            simp [(Finset.mem_filter.mp ht).2]
      _ = ∑ i : Fin k, q i * i.val := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_const, hw i, Nat.nsmul_eq_mul]
  have heq : ∑ t : Fin M, (b t).val = ∑ t : Fin M, (a t).val := by
    rw [hsum b hb, hsum a ha]
  funext t
  apply Fin.ext
  by_contra hne
  have hlt : (b t).val < (a t).val := Nat.lt_of_le_of_ne (hle t) (Ne.symm hne)
  have hstrict : ∑ s : Fin M, (b s).val < ∑ s : Fin M, (a s).val :=
    Finset.sum_lt_sum (fun s _ => hle s) ⟨t, Finset.mem_univ t, hlt⟩
  exact (ne_of_lt hstrict) heq

omit [DecidableEq Y] [Fintype X] [Fintype Y] in
/-- Step 2 (Pigeonhole Safe-Column Lemma): for any clutter-reduced `K` and any
receiver word `x : Fin M → X`, EITHER `x` is already covered by a balanced
column `c(a)` (in fact `x = r(a)`), OR there exists a safe column `y` covering `x`
and avoiding every designated balanced receiver `r(a)`. -/
theorem pigeonhole_safe_column_of_type {K : X → Y → Prop} {k M : ℕ}
    (hK : ClutterReduced K) (T : LowerTriangular K k)
    (q : Fin k → ℕ) (hM : (∑ i, q i) = M)
    (x : Fin M → X) :
    (∃ a : Fin M → Fin k, HasType q a ∧ TensorPow K M x (fun t => T.c (a t)))
    ∨
    (∃ y : Fin M → Y,
      TensorPow K M x y ∧
      ∀ a : Fin M → Fin k, HasType q a →
        ¬ TensorPow K M (fun t => T.r (a t)) y) := by
  classical
  let F (i : Fin k) : Finset (Fin M) :=
    Finset.univ.filter fun t => x t = T.r i
  let U : Finset (Fin M) := (Finset.univ : Finset (Fin k)).biUnion F
  have hmF (i : Fin k) (t : Fin M) : t ∈ F i ↔ x t = T.r i := by
    simp [F]
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint F := by
    intro i _ j _ hij
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro t hi hj
    exact hij (T.r_injective (((hmF i t).mp hi).symm.trans ((hmF j t).mp hj)))
  have hcount : U.card = ∑ i : Fin k, (F i).card := Finset.card_biUnion hdisj
  by_cases hall : ∀ i : Fin k, (F i).card = q i
  · left
    have hU : U = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hcount, Fintype.card_fin]
      simpa only [hall] using hM
    have hex : ∀ t : Fin M, ∃ i : Fin k, x t = T.r i := by
      intro t
      have ht : t ∈ U := by rw [hU]; exact Finset.mem_univ t
      rcases Finset.mem_biUnion.mp ht with ⟨i, _, hi⟩
      exact ⟨i, (hmF i t).mp hi⟩
    choose a ha_eq using hex
    refine ⟨a, ?_, fun t => by rw [ha_eq t]; exact T.diag (a t)⟩
    intro i
    have hfilt : (Finset.univ.filter fun t => a t = i) = F i := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hmF]
      constructor
      · intro h
        rw [ha_eq t, h]
      · intro h
        exact T.r_injective ((ha_eq t).symm.trans h)
    exact (congrArg Finset.card hfilt).trans (hall i)
  · right
    have hsum_le : (∑ i : Fin k, (F i).card) ≤ M := by
      rw [← hcount]
      simpa only [Fintype.card_fin] using Finset.card_le_univ U
    have hex_lt : ∃ i : Fin k, (F i).card < q i := by
      by_contra hno
      have hge (i : Fin k) : q i ≤ (F i).card :=
        Nat.le_of_not_gt (fun hi => hno ⟨i,hi⟩)
      apply hall
      intro i
      apply Nat.le_antisymm _ (hge i)
      by_contra hi
      have hit : q i < (F i).card := Nat.lt_of_not_ge hi
      have hstrict : (∑ j : Fin k, q j) < ∑ j : Fin k, (F j).card :=
        Finset.sum_lt_sum (fun j _ => hge j) ⟨i, Finset.mem_univ i, hit⟩
      rw [hM] at hstrict
      exact (Nat.not_le_of_gt hstrict) hsum_le
    rcases hex_lt with ⟨i₀, hi₀⟩
    have hstep : ∀ t : Fin M,
        ∃ y : Y, K (x t) y ∧ (x t ≠ T.r i₀ → ¬ K (T.r i₀) y) := by
      intro t
      by_cases hx : x t = T.r i₀
      · exact ⟨T.c i₀, by rw [hx]; exact T.diag i₀, fun h => (h hx).elim⟩
      · rcases hK.2 (x t) (T.r i₀) hx with ⟨y, hxy, hnot⟩
        exact ⟨y, hxy, fun _ => hnot⟩
    choose y hy_cov hy_avoid using hstep
    refine ⟨y, hy_cov, ?_⟩
    intro a ha hinc
    have hlt_card : (F i₀).card < (Finset.univ.filter fun t => a t = i₀).card := by
      rw [ha i₀]
      exact hi₀
    rcases Finset.exists_mem_notMem_of_card_lt_card hlt_card with ⟨t₀, ht₀_a, ht₀_x⟩
    have ha_t₀ : a t₀ = i₀ := (Finset.mem_filter.mp ht₀_a).2
    have hx_t₀ : x t₀ ≠ T.r i₀ := fun h => ht₀_x ((hmF i₀ t₀).mpr h)
    have hhit : K (T.r i₀) (y t₀) := by rw [← ha_t₀]; exact hinc t₀
    exact hy_avoid t₀ hx_t₀ hhit

end HellyClutterArbitraryQuota

#print axioms HellyClutterArbitraryQuota.same_type_private
#print axioms HellyClutterArbitraryQuota.pigeonhole_safe_column_of_type
