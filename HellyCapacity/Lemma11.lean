module
public import HellyCapacity.Basic
@[expose] public section




open Finset

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace HellyCapacity

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Number of occurrences of the letter `i` in the word `a`. -/
def cnt {M k : ℕ} (a : Fin M → Fin k) (i : Fin k) : ℕ :=
  (univ.filter fun t => a t = i).card

/-- The words with multiplicity vector `m` (the index set of the balanced family `C_m`). -/
def balancedWords (M : ℕ) {k : ℕ} (m : Fin k → ℕ) : Finset (Fin M → Fin k) :=
  univ.filter fun a => ∀ i, cnt a i = m i

theorem sum_cnt {M k : ℕ} (a : Fin M → Fin k) : ∑ i, cnt a i = M := by
  have := Finset.sum_fiberwise (univ : Finset (Fin M)) a (fun _ => (1 : ℕ))
  simpa [cnt] using this

theorem sum_val_eq_sum_cnt {M k : ℕ} (a : Fin M → Fin k) :
    ∑ t, ((a t : Fin k) : ℕ) = ∑ i, cnt a i * (i : ℕ) := by
  rw [← Finset.sum_fiberwise (univ : Finset (Fin M)) a (fun t => ((a t : Fin k) : ℕ))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl (g := fun _ => (i : ℕ)) (fun t ht => by
    rw [(mem_filter.1 ht).2])]
  simp [cnt]

/-- Step 1 of the paper's proof: privacy inside the balanced family. -/
theorem balanced_private {R : α → β → Prop} {k : ℕ} {r : Fin k → α} {c : Fin k → β}
    (hT : IsLowerTriangular R r c) {M : ℕ} {m : Fin k → ℕ} {a b : Fin M → Fin k}
    (ha : a ∈ balancedWords M m) (hb : b ∈ balancedWords M m)
    (hab : ∀ t, R (r (a t)) (c (b t))) : b = a := by
  have hle : ∀ t ∈ (univ : Finset (Fin M)), ((b t : Fin k) : ℕ) ≤ ((a t : Fin k) : ℕ) :=
    fun t _ => hT.2 _ _ (hab t)
  have hsum : ∑ t, ((b t : Fin k) : ℕ) = ∑ t, ((a t : Fin k) : ℕ) := by
    rw [sum_val_eq_sum_cnt, sum_val_eq_sum_cnt]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(mem_filter.1 ha).2 i, (mem_filter.1 hb).2 i]
  have := (Finset.sum_eq_sum_iff_of_le hle).1 hsum
  funext t
  exact Fin.ext (this t (mem_univ t))

/-- **Lemma 1.1 (core form).**  For a clutter-reduced `R` with a lower-triangular template of
size `k`, and any multiplicity vector `m`, the number of words with multiplicity vector `m`
is at most `h_M(R)`.  (When `∑ m ≠ M` the left side is `0`.) -/
theorem card_balancedWords_le_hNum {R : α → β → Prop} (hR : ClutterReduced R) {k : ℕ}
    {r : Fin k → α} {c : Fin k → β} (hT : IsLowerTriangular R r c) (M : ℕ)
    (m : Fin k → ℕ) : (balancedWords M m).card ≤ hNum (tensorPow R M) := by
  set A := balancedWords M m with hA
  rcases A.eq_empty_or_nonempty with hAe | ⟨a0, ha0⟩
  · simp [hAe]
  -- `∑ m = M`
  have hmM : ∑ i, m i = M := by
    rw [← sum_cnt a0]
    exact Finset.sum_congr rfl fun i _ => ((mem_filter.1 ha0).2 i).symm
  have hrinj := hT.injective_r
  have hcinj := hT.injective_c
  -- the balanced family and the safe columns
  let col : (Fin M → Fin k) → (Fin M → β) := fun a t => c (a t)
  have hcol : Function.Injective col := fun a b h => funext fun t => hcinj (congrFun h t)
  let C := A.image col
  let Safe : Finset (Fin M → β) :=
    univ.filter fun y => ∀ a ∈ A, ¬ tensorPow R M (fun t => r (a t)) y
  let F := C ∪ Safe
  have hCcard : C.card = A.card := card_image_of_injective _ hcol
  rw [← hCcard]
  refine card_le_hNum_of_completion (F := F) ?_ ?_
  · -- Step 2: `F` covers every row word.
    intro x
    let n : Fin k → ℕ := fun i => (univ.filter fun t => x t = r i).card
    by_cases hlt : ∃ i, n i < m i
    · -- a safe column covers `x`
      obtain ⟨i, hi⟩ := hlt
      have hsep : ∀ t, x t ≠ r i → ∃ y, R (x t) y ∧ ¬ R (r i) y := fun t h => hR _ _ h
      let y : Fin M → β := fun t => if h : x t = r i then c i else (hsep t h).choose
      have hxy : tensorPow R M x y := by
        intro t
        simp only [y]
        split_ifs with h
        · rw [h]; exact hT.1 i
        · exact (hsep t h).choose_spec.1
      refine ⟨y, mem_union_right _ (mem_filter.2 ⟨mem_univ _, fun a ha hay => ?_⟩), hxy⟩
      have hcard : (univ.filter fun t => x t = r i).card <
          (univ.filter fun t => a t = i).card := by
        have := (mem_filter.1 ha).2 i
        simp only [cnt] at this
        rw [this]; exact hi
      obtain ⟨t, ht, ht'⟩ := exists_mem_notMem_of_card_lt_card hcard
      have hat : a t = i := (mem_filter.1 ht).2
      have hxt : x t ≠ r i := fun h => ht' (mem_filter.2 ⟨mem_univ _, h⟩)
      have hy : ¬ R (r i) (y t) := by
        simp only [y]
        split_ifs with h
        · exact absurd h hxt
        · exact (hsep t h).choose_spec.2
      exact hy (hat ▸ hay t)
    · -- every letter occurs exactly `m_i` times, so `x` is a balanced receiver word
      push Not at hlt
      let g : Fin M → ℕ := fun t => (univ.filter fun i => x t = r i).card
      have hg1 : ∀ t ∈ (univ : Finset (Fin M)), g t ≤ 1 := fun t _ => by
        refine card_le_one.2 fun i hi j hj => hrinj ?_
        exact (mem_filter.1 hi).2.symm.trans (mem_filter.1 hj).2
      have hng : ∑ i, n i = ∑ t, g t := by
        have e1 : ∀ i, n i = ∑ t, if x t = r i then 1 else 0 := fun i => card_filter _ _
        have e2 : ∀ t, g t = ∑ i, if x t = r i then 1 else 0 := fun t => card_filter _ _
        rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_congr rfl (fun t _ => e2 t)]
        exact Finset.sum_comm
      have hgsum : ∑ t, g t = ∑ _t : Fin M, 1 := by
        refine le_antisymm (Finset.sum_le_sum hg1) ?_
        rw [← hng]
        calc ∑ _t : Fin M, 1 = ∑ i, m i := by simp [hmM]
          _ ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => hlt i
      have hg := (Finset.sum_eq_sum_iff_of_le hg1).1 hgsum
      have hex : ∀ t, ∃ i, x t = r i := fun t => by
        obtain ⟨i, hi⟩ := card_eq_one.1 (hg t (mem_univ t))
        have : i ∈ univ.filter fun i => x t = r i := by
          have hi' : (univ.filter fun i => x t = r i) = {i} := hi
          rw [hi']; exact mem_singleton_self i
        exact ⟨i, (mem_filter.1 this).2⟩
      choose a ha using hex
      have hcnt : ∀ i, cnt a i = n i := fun i => by
        simp only [cnt, n]
        congr 1
        ext t
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro h; rw [ha t, h]
        · intro h; exact hrinj ((ha t).symm.trans h)
      have hnm : ∀ i, n i = m i := by
        have hle : ∀ i ∈ (univ : Finset (Fin k)), m i ≤ n i := fun i _ => hlt i
        have hsum : ∑ i, m i = ∑ i, n i := by
          rw [hng, hgsum, hmM]; simp
        exact fun i => ((Finset.sum_eq_sum_iff_of_le hle).1 hsum i (mem_univ i)).symm
      have haA : a ∈ A := mem_filter.2 ⟨mem_univ _, fun i => (hcnt i).trans (hnm i)⟩
      refine ⟨col a, mem_union_left _ (mem_image_of_mem _ haA), fun t => ?_⟩
      rw [ha t]; exact hT.1 _
  · -- Steps 1 and 3: each balanced column has a private receiver inside `F`.
    intro cc hcc
    obtain ⟨a, haA, rfl⟩ := mem_image.1 hcc
    refine ⟨fun t => r (a t), fun f hf hrf => ?_⟩
    rcases mem_union.1 hf with hfC | hfS
    · obtain ⟨b, hbA, rfl⟩ := mem_image.1 hfC
      rw [balanced_private hT haA hbA hrf]
    · exact absurd hrf ((mem_filter.1 hfS).2 a haA)

/-- **Counting corollary** (used for Theorem 1).  For a clutter-reduced `R` with a
lower-triangular template of size `k`, `k^M ≤ (M+1)^k · h_M(R)` for every `M`. -/
theorem pow_le_mul_hNum {R : α → β → Prop} (hR : ClutterReduced R) {k : ℕ}
    {r : Fin k → α} {c : Fin k → β} (hT : IsLowerTriangular R r c) (M : ℕ) :
    k ^ M ≤ (M + 1) ^ k * hNum (tensorPow R M) := by
  let v : (Fin M → Fin k) → (Fin k → Fin (M + 1)) := fun a i =>
    ⟨cnt a i, Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))⟩
  have h1 : (univ : Finset (Fin M → Fin k)).card =
      ∑ w ∈ (univ : Finset (Fin k → Fin (M + 1))),
        (univ.filter fun a => v a = w).card :=
    card_eq_sum_card_fiberwise fun _ _ => mem_univ _
  have h2 : ∀ w ∈ (univ : Finset (Fin k → Fin (M + 1))),
      (univ.filter fun a => v a = w).card ≤ hNum (tensorPow R M) := fun w _ => by
    refine le_trans (card_le_card fun a ha => ?_)
      (card_balancedWords_le_hNum hR hT M fun i => (w i : ℕ))
    refine mem_filter.2 ⟨mem_univ _, fun i => ?_⟩
    have := congrFun (mem_filter.1 ha).2 i
    show cnt a i = (w i : ℕ)
    rw [← this]
  have h3 := Finset.sum_le_card_nsmul _ _ _ h2
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul] at h1 h3
  rw [h1]; exact h3

end HellyCapacity
