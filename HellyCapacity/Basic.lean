module
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section




open Finset

open scoped Classical

-- The finiteness instances are kept as section variables for readability; some lemmas do not
-- need all of them.  This only silences a style linter.
set_option linter.unusedSectionVars false

noncomputable section

namespace HellyCapacity

variable {α β α' β' : Type*} [Fintype α] [Fintype β] [Fintype α'] [Fintype β']



/-- `C` covers every row of `R`. -/
def IsCover (R : α → β → Prop) (C : Finset β) : Prop :=
  ∀ x, ∃ c ∈ C, R x c

/-- Paper §0 (1): `C` is an inclusion-minimal column cover — it covers every row, and every
`c ∈ C` has a private row `w` that is related, among the members of `C`, to `c` only. -/
def IsMinimalCover (R : α → β → Prop) (C : Finset β) : Prop :=
  IsCover R C ∧ ∀ c ∈ C, ∃ w, R w c ∧ ∀ c' ∈ C, R w c' → c' = c

/-- Paper §0 (2): an induced matching `r_i ∼ c_j ↔ i = j`. -/
def IsInducedMatching (R : α → β → Prop) {ι : Type*} (r : ι → α) (c : ι → β) : Prop :=
  ∀ i j, R (r i) (c j) ↔ i = j

/-- Paper §0 (3): a lower-triangular template `r_i ∼ c_i` and `r_i ∼ c_j → j ≤ i`. -/
def IsLowerTriangular (R : α → β → Prop) {k : ℕ} (r : Fin k → α) (c : Fin k → β) : Prop :=
  (∀ i, R (r i) (c i)) ∧ ∀ i j, R (r i) (c j) → j ≤ i

/-- The covering-private (Helly) number: maximum size of an inclusion-minimal cover
(`0` if no cover exists, which cannot happen when no row is empty). -/
def hNum (R : α → β → Prop) : ℕ :=
  ((univ : Finset (Finset β)).filter (IsMinimalCover R)).sup Finset.card

/-- The induced-matching number. -/
def mNum (R : α → β → Prop) : ℕ :=
  Nat.findGreatest (fun k => ∃ r : Fin k → α, ∃ c : Fin k → β, IsInducedMatching R r c)
    (Fintype.card α)

/-- The triangular-support number. -/
def tNum (R : α → β → Prop) : ℕ :=
  Nat.findGreatest (fun k => ∃ r : Fin k → α, ∃ c : Fin k → β, IsLowerTriangular R r c)
    (Fintype.card α)

/-- No empty row. -/
def NoEmptyRow (R : α → β → Prop) : Prop := ∀ x, ∃ y, R x y

/-- Clutter-reduced: for distinct rows `x ≠ x'`, `N(x) ⊄ N(x')`. -/
def ClutterReduced (R : α → β → Prop) : Prop :=
  ∀ x x', x ≠ x' → ∃ y, R x y ∧ ¬ R x' y

/-- The `N`-th tensor (direct) power `K^{⊗N}` on words. -/
def tensorPow (K : α → β → Prop) (N : ℕ) : (Fin N → α) → (Fin N → β) → Prop :=
  fun x y => ∀ t, K (x t) (y t)

/-- Tensor product of two relations. -/
def prodRel (R : α → β → Prop) (S : α' → β' → Prop) : α × α' → β × β' → Prop :=
  fun x y => R x.1 y.1 ∧ S x.2 y.2

/-- `h_N(K)`. -/
def hN (K : α → β → Prop) (N : ℕ) : ℕ := hNum (tensorPow K N)
/-- `m_N(K)`. -/
def mN (K : α → β → Prop) (N : ℕ) : ℕ := mNum (tensorPow K N)
/-- `t_N(K)`. -/
def tN (K : α → β → Prop) (N : ℕ) : ℕ := tNum (tensorPow K N)



section Basic

variable {R : α → β → Prop}

theorem le_hNum {C : Finset β} (hC : IsMinimalCover R C) : C.card ≤ hNum R :=
  le_sup (f := Finset.card) (mem_filter.2 ⟨mem_univ _, hC⟩)

theorem exists_minimalCover_card_eq (h : ∃ C, IsMinimalCover R C) :
    ∃ C, IsMinimalCover R C ∧ C.card = hNum R := by
  obtain ⟨C0, hC0⟩ := h
  obtain ⟨C, hC, hCeq⟩ := exists_mem_eq_sup ((univ : Finset (Finset β)).filter
    (IsMinimalCover R)) ⟨C0, mem_filter.2 ⟨mem_univ _, hC0⟩⟩ Finset.card
  exact ⟨C, (mem_filter.1 hC).2, hCeq.symm⟩

/-- Pruning: every cover contains an inclusion-minimal cover. -/
theorem exists_minimalCover_subset {F : Finset β} (hF : IsCover R F) :
    ∃ G ⊆ F, IsMinimalCover R G := by
  obtain ⟨G, hGmem, hGmin⟩ := exists_min_image (F.powerset.filter (IsCover R)) Finset.card
    ⟨F, mem_filter.2 ⟨mem_powerset_self F, hF⟩⟩
  obtain ⟨hGF, hGcov⟩ := mem_filter.1 hGmem
  refine ⟨G, mem_powerset.1 hGF, hGcov, fun c hc => ?_⟩
  have hnot : ¬ IsCover R (G.erase c) := by
    intro hcov
    have := hGmin (G.erase c) (mem_filter.2 ⟨mem_powerset.2
      ((erase_subset c G).trans (mem_powerset.1 hGF)), hcov⟩)
    have h2 := card_erase_lt_of_mem hc
    omega
  simp only [IsCover, not_forall, not_exists, not_and] at hnot
  obtain ⟨w, hw⟩ := hnot
  obtain ⟨c'', hc''G, hwc''⟩ := hGcov w
  have hc''c : c'' = c := by
    by_contra hne
    exact hw c'' (mem_erase.2 ⟨hne, hc''G⟩) hwc''
  subst hc''c
  refine ⟨w, hwc'', fun c' hc' hwc' => ?_⟩
  by_contra hne
  exact hw c' (mem_erase.2 ⟨hne, hc'⟩) hwc'

/-- **Completion principle** (paper, proof of Lemma 1.1, Step 3): if `F` is a cover and every
member of `C` has a row that, inside `F`, is related only to it, then `|C| ≤ h(R)`. -/
theorem card_le_hNum_of_completion {F C : Finset β} (hF : IsCover R F)
    (hpriv : ∀ c ∈ C, ∃ w, ∀ f ∈ F, R w f → f = c) : C.card ≤ hNum R := by
  obtain ⟨G, hGF, hG⟩ := exists_minimalCover_subset hF
  refine le_trans (card_le_card fun c hc => ?_) (le_hNum hG)
  obtain ⟨w, hw⟩ := hpriv c hc
  obtain ⟨g, hgG, hwg⟩ := hG.1 w
  have := hw g (hGF hgG) hwg
  exact this ▸ hgG

theorem IsInducedMatching.injective_r {ι : Type*} {r : ι → α} {c : ι → β}
    (h : IsInducedMatching R r c) : Function.Injective r := by
  intro i j hij
  have : R (r j) (c i) := hij ▸ (h i i).2 rfl
  exact ((h j i).1 this).symm

theorem IsLowerTriangular.injective_r {k : ℕ} {r : Fin k → α} {c : Fin k → β}
    (h : IsLowerTriangular R r c) : Function.Injective r := by
  intro i j hij
  have h1 : R (r i) (c j) := hij ▸ h.1 j
  have h2 : R (r j) (c i) := hij ▸ h.1 i
  exact le_antisymm (h.2 j i h2) (h.2 i j h1)

theorem IsLowerTriangular.injective_c {k : ℕ} {r : Fin k → α} {c : Fin k → β}
    (h : IsLowerTriangular R r c) : Function.Injective c := by
  intro i j hij
  have h1 : R (r i) (c j) := hij ▸ h.1 i
  have h2 : R (r j) (c i) := hij ▸ h.1 j
  exact le_antisymm (h.2 j i h2) (h.2 i j h1)

theorem le_mNum_of_matching {ι : Type*} [Fintype ι] {r : ι → α} {c : ι → β}
    (h : IsInducedMatching R r c) : Fintype.card ι ≤ mNum R := by
  let e := Fintype.equivFin ι
  refine Nat.le_findGreatest (Fintype.card_le_of_injective r h.injective_r)
    ⟨r ∘ e.symm, c ∘ e.symm, fun i j => ?_⟩
  simp [Function.comp, h (e.symm i) (e.symm j)]

theorem le_tNum_of_triangular {k : ℕ} {r : Fin k → α} {c : Fin k → β}
    (h : IsLowerTriangular R r c) : k ≤ tNum R := by
  refine Nat.le_findGreatest ?_ ⟨r, c, h⟩
  simpa using Fintype.card_le_of_injective r h.injective_r

theorem exists_matching_mNum :
    ∃ r : Fin (mNum R) → α, ∃ c : Fin (mNum R) → β, IsInducedMatching R r c :=
  Nat.findGreatest_spec (P := fun k => ∃ r : Fin k → α, ∃ c : Fin k → β,
    IsInducedMatching R r c) (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, fun i => i.elim0⟩

theorem exists_triangular_tNum :
    ∃ r : Fin (tNum R) → α, ∃ c : Fin (tNum R) → β, IsLowerTriangular R r c :=
  Nat.findGreatest_spec (P := fun k => ∃ r : Fin k → α, ∃ c : Fin k → β,
    IsLowerTriangular R r c) (Nat.zero_le _) ⟨Fin.elim0, Fin.elim0, fun i => i.elim0,
      fun i => i.elim0⟩

theorem tNum_le_card : tNum R ≤ Fintype.card α := Nat.findGreatest_le _

/-- Lemma 0.1 (2), first inequality: `h ≤ m` (private witnesses form an induced matching). -/
theorem hNum_le_mNum : hNum R ≤ mNum R := by
  refine Finset.sup_le fun C hC => ?_
  have hC' := (mem_filter.1 hC).2
  choose w hwc hwpriv using hC'.2
  have hmatch : IsInducedMatching R (fun c : C => w c.1 c.2) (fun c : C => c.1) := by
    intro i j
    constructor
    · intro hij
      exact (Subtype.ext (hwpriv i.1 i.2 j.1 j.2 hij)).symm
    · rintro rfl
      exact hwc i.1 i.2
  simpa using le_mNum_of_matching hmatch

/-- Lemma 0.1 (2), second inequality: `m ≤ t` (an induced matching is lower-triangular). -/
theorem mNum_le_tNum : mNum R ≤ tNum R := by
  refine Nat.findGreatest_mono_left (fun k ⟨r, c, h⟩ => ⟨r, c, fun i => (h i i).2 rfl,
    fun i j hij => ?_⟩) _
  exact le_of_eq ((h i j).1 hij).symm

/-- Lemma 0.1 (1): with a nonempty row set and no empty row, `1 ≤ h`. -/
theorem one_le_hNum [Nonempty α] (hR : NoEmptyRow R) : 1 ≤ hNum R := by
  have hcov : IsCover R (univ : Finset β) := fun x => by
    obtain ⟨y, hy⟩ := hR x
    exact ⟨y, mem_univ _, hy⟩
  obtain ⟨G, -, hG⟩ := exists_minimalCover_subset hcov
  obtain ⟨c, hc, -⟩ := hG.1 (Classical.arbitrary α)
  exact le_trans (card_pos.2 ⟨c, hc⟩) (le_hNum hG)

end Basic



section Equiv

variable {R : α → β → Prop} {R' : α' → β' → Prop}

theorem hNum_le_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    hNum R ≤ hNum R' := by
  refine Finset.sup_le fun C hC => ?_
  have hC' := (mem_filter.1 hC).2
  have hmin : IsMinimalCover R' (C.map f.toEmbedding) := by
    refine ⟨fun x' => ?_, fun c' hc' => ?_⟩
    · obtain ⟨c, hc, hxc⟩ := hC'.1 (e.symm x')
      refine ⟨f c, mem_map_of_mem _ hc, ?_⟩
      simpa using (hrel _ _).1 hxc
    · obtain ⟨c, hc, rfl⟩ := mem_map.1 hc'
      obtain ⟨w, hwc, hw⟩ := hC'.2 c hc
      refine ⟨e w, (hrel _ _).1 hwc, fun d hd hwd => ?_⟩
      obtain ⟨d0, hd0, rfl⟩ := mem_map.1 hd
      have := hw d0 hd0 ((hrel _ _).2 hwd)
      simp [this]
  simpa using le_hNum hmin

theorem hNum_eq_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    hNum R = hNum R' :=
  le_antisymm (hNum_le_of_equiv e f hrel)
    (hNum_le_of_equiv e.symm f.symm fun x y => by simpa using (hrel (e.symm x) (f.symm y)).symm)

theorem mNum_le_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    mNum R ≤ mNum R' := by
  obtain ⟨r, c, h⟩ := exists_matching_mNum (R := R)
  have : IsInducedMatching R' (e ∘ r) (f ∘ c) := fun i j => by
    simpa [Function.comp] using (hrel (r i) (c j)).symm.trans (h i j)
  simpa using le_mNum_of_matching this

theorem tNum_le_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    tNum R ≤ tNum R' := by
  obtain ⟨r, c, h⟩ := exists_triangular_tNum (R := R)
  refine le_tNum_of_triangular (r := e ∘ r) (c := f ∘ c) ⟨fun i => ?_, fun i j hij => ?_⟩
  · exact (hrel _ _).1 (h.1 i)
  · exact h.2 i j ((hrel _ _).2 hij)

theorem mNum_eq_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    mNum R = mNum R' :=
  le_antisymm (mNum_le_of_equiv e f hrel)
    (mNum_le_of_equiv e.symm f.symm fun x y => by simpa using (hrel (e.symm x) (f.symm y)).symm)

theorem tNum_eq_of_equiv (e : α ≃ α') (f : β ≃ β') (hrel : ∀ x y, R x y ↔ R' (e x) (f y)) :
    tNum R = tNum R' :=
  le_antisymm (tNum_le_of_equiv e f hrel)
    (tNum_le_of_equiv e.symm f.symm fun x y => by simpa using (hrel (e.symm x) (f.symm y)).symm)

end Equiv



section Product

variable {R : α → β → Prop} {S : α' → β' → Prop}

theorem hNum_mul_le_prod : hNum R * hNum S ≤ hNum (prodRel R S) := by
  by_cases hR : ∃ C, IsMinimalCover R C
  swap
  · have : hNum R = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
      exact absurd ⟨C, (mem_filter.1 hC).2⟩ hR
    simp [this]
  by_cases hS : ∃ C, IsMinimalCover S C
  swap
  · have : hNum S = 0 := by
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun C hC => ?_)
      exact absurd ⟨C, (mem_filter.1 hC).2⟩ hS
    simp [this]
  obtain ⟨C, hC, hCc⟩ := exists_minimalCover_card_eq hR
  obtain ⟨D, hD, hDc⟩ := exists_minimalCover_card_eq hS
  have hmin : IsMinimalCover (prodRel R S) (C ×ˢ D) := by
    refine ⟨fun x => ?_, fun cd hcd => ?_⟩
    · obtain ⟨c, hc, hxc⟩ := hC.1 x.1
      obtain ⟨d, hd, hxd⟩ := hD.1 x.2
      exact ⟨(c, d), mem_product.2 ⟨hc, hd⟩, hxc, hxd⟩
    · obtain ⟨hc, hd⟩ := mem_product.1 hcd
      obtain ⟨w, hwc, hw⟩ := hC.2 _ hc
      obtain ⟨v, hvd, hv⟩ := hD.2 _ hd
      refine ⟨(w, v), ⟨hwc, hvd⟩, fun cd' hcd' h' => ?_⟩
      obtain ⟨hc', hd'⟩ := mem_product.1 hcd'
      exact Prod.ext (hw _ hc' h'.1) (hv _ hd' h'.2)
  rw [← hCc, ← hDc, ← card_product]
  exact le_hNum hmin

theorem mNum_mul_le_prod : mNum R * mNum S ≤ mNum (prodRel R S) := by
  obtain ⟨r, c, h⟩ := exists_matching_mNum (R := R)
  obtain ⟨r', c', h'⟩ := exists_matching_mNum (R := S)
  have hm : IsInducedMatching (prodRel R S) (fun p : Fin (mNum R) × Fin (mNum S) =>
      (r p.1, r' p.2)) (fun p => (c p.1, c' p.2)) := by
    intro p q
    simp only [prodRel, h p.1 q.1, h' p.2 q.2, Prod.ext_iff]
  simpa using le_mNum_of_matching hm

theorem tNum_mul_le_prod : tNum R * tNum S ≤ tNum (prodRel R S) := by
  obtain ⟨r, c, h⟩ := exists_triangular_tNum (R := R)
  obtain ⟨r', c', h'⟩ := exists_triangular_tNum (R := S)
  let e := (finProdFinEquiv (m := tNum R) (n := tNum S)).symm
  refine le_tNum_of_triangular (r := fun i => (r (e i).1, r' (e i).2))
    (c := fun i => (c (e i).1, c' (e i).2)) ⟨fun i => ⟨h.1 _, h'.1 _⟩, fun i j hij => ?_⟩
  have h1 := h.2 _ _ hij.1
  have h2 := h'.2 _ _ hij.2
  have hi : i = finProdFinEquiv (e i) := (Equiv.apply_symm_apply _ _).symm
  have hj : j = finProdFinEquiv (e j) := (Equiv.apply_symm_apply _ _).symm
  rw [hi, hj, Fin.le_iff_val_le_val, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
  rw [Fin.le_iff_val_le_val] at h1 h2
  have := Nat.mul_le_mul_left (tNum S) h1
  omega

end Product



section Tensor

variable (K : α → β → Prop)

theorem tensorPow_add_iff (a b : ℕ) (x : (Fin a → α) × (Fin b → α))
    (y : (Fin a → β) × (Fin b → β)) :
    prodRel (tensorPow K a) (tensorPow K b) x y ↔
      tensorPow K (a + b) (Fin.appendEquiv a b x) (Fin.appendEquiv a b y) := by
  simp only [prodRel, tensorPow, Fin.appendEquiv_apply]
  constructor
  · rintro ⟨h1, h2⟩ t
    refine Fin.addCases (fun i => ?_) (fun i => ?_) t
    · simpa using h1 i
    · simpa using h2 i
  · intro h
    exact ⟨fun i => by simpa using h (Fin.castAdd b i), fun i => by simpa using h (Fin.natAdd a i)⟩

/-- `(Fin M → Fin L → α) ≃ (Fin (M * L) → α)`. -/
def wordEquiv (M L : ℕ) (γ : Type*) : (Fin M → Fin L → γ) ≃ (Fin (M * L) → γ) :=
  (Equiv.curry (Fin M) (Fin L) γ).symm.trans (Equiv.arrowCongr finProdFinEquiv (Equiv.refl γ))

theorem wordEquiv_apply {M L : ℕ} {γ : Type*} (x : Fin M → Fin L → γ) (u : Fin (M * L)) :
    wordEquiv M L γ x u = x (finProdFinEquiv.symm u).1 (finProdFinEquiv.symm u).2 := by
  simp [wordEquiv, Equiv.arrowCongr_apply]

theorem tensorPow_tensorPow_iff (M L : ℕ) (x : Fin M → Fin L → α) (y : Fin M → Fin L → β) :
    tensorPow (tensorPow K L) M x y ↔
      tensorPow K (M * L) (wordEquiv M L α x) (wordEquiv M L β y) := by
  simp only [tensorPow, wordEquiv_apply]
  constructor
  · intro h u
    exact h _ _
  · intro h t s
    simpa using h (finProdFinEquiv (t, s))

/-- `h_{a+b} ≥ h_a h_b` (Lemma 0.1 (1)). -/
theorem hN_mul_le_add (a b : ℕ) : hN K a * hN K b ≤ hN K (a + b) :=
  hNum_mul_le_prod.trans (hNum_le_of_equiv _ _ (tensorPow_add_iff K a b))

/-- `m_{a+b} ≥ m_a m_b` (Lemma 0.1 (1)). -/
theorem mN_mul_le_add (a b : ℕ) : mN K a * mN K b ≤ mN K (a + b) :=
  mNum_mul_le_prod.trans (mNum_le_of_equiv _ _ (tensorPow_add_iff K a b))

/-- `t_{a+b} ≥ t_a t_b` (Lemma 0.1 (1)). -/
theorem tN_mul_le_add (a b : ℕ) : tN K a * tN K b ≤ tN K (a + b) :=
  tNum_mul_le_prod.trans (tNum_le_of_equiv _ _ (tensorPow_add_iff K a b))

/-- `h_M(K^{⊗L}) = h_{ML}(K)`. -/
theorem hNum_tensorPow_tensorPow (M L : ℕ) :
    hNum (tensorPow (tensorPow K L) M) = hN K (M * L) :=
  hNum_eq_of_equiv _ _ (tensorPow_tensorPow_iff K M L)

theorem hN_le_mN (N : ℕ) : hN K N ≤ mN K N := hNum_le_mNum
theorem mN_le_tN (N : ℕ) : mN K N ≤ tN K N := mNum_le_tNum
theorem tN_le_pow (N : ℕ) : tN K N ≤ Fintype.card α ^ N := by
  simpa [tN] using tNum_le_card (R := tensorPow K N)

theorem one_le_hN [Nonempty α] (hK : NoEmptyRow K) (N : ℕ) : 1 ≤ hN K N := by
  refine one_le_hNum fun x => ?_
  choose y hy using hK
  exact ⟨fun t => y (x t), fun t => hy (x t)⟩

/-- Lemma 0.1 (4): tensor powers of a clutter-reduced relation without empty rows are
clutter-reduced. -/
theorem clutterReduced_tensorPow (hK0 : NoEmptyRow K) (hK : ClutterReduced K) (N : ℕ) :
    ClutterReduced (tensorPow K N) := by
  intro x x' hxx'
  obtain ⟨t, ht⟩ : ∃ t, x t ≠ x' t := Function.ne_iff.1 hxx'
  obtain ⟨y0, hy0, hy0'⟩ := hK _ _ ht
  choose y hy using hK0
  refine ⟨Function.update (fun s => y (x s)) t y0, fun s => ?_, fun h => hy0' ?_⟩
  · by_cases hs : s = t
    · subst hs; simpa using hy0
    · simpa [Function.update_of_ne hs] using hy (x s)
  · simpa using h t

theorem noEmptyRow_tensorPow (hK0 : NoEmptyRow K) (N : ℕ) : NoEmptyRow (tensorPow K N) := by
  intro x
  choose y hy using hK0
  exact ⟨fun t => y (x t), fun t => hy (x t)⟩

/-- Lemma 0.1 (4), binary-product form: `K₁ ⊗ K₂` is clutter-reduced when both factors are
clutter-reduced with no empty rows. -/
theorem clutterReduced_prodRel {S : α' → β' → Prop} (hK0 : NoEmptyRow K) (hS0 : NoEmptyRow S)
    (hK : ClutterReduced K) (hS : ClutterReduced S) : ClutterReduced (prodRel K S) := by
  rintro ⟨x1, x2⟩ ⟨x1', x2'⟩ hne
  by_cases h1 : x1 = x1'
  · subst h1
    have h2 : x2 ≠ x2' := fun h => hne (by rw [h])
    obtain ⟨y2, hy2, hy2'⟩ := hS _ _ h2
    obtain ⟨y1, hy1⟩ := hK0 x1
    exact ⟨(y1, y2), ⟨hy1, hy2⟩, fun h => hy2' h.2⟩
  · obtain ⟨y1, hy1, hy1'⟩ := hK _ _ h1
    obtain ⟨y2, hy2⟩ := hS0 x2
    exact ⟨(y1, y2), ⟨hy1, hy2⟩, fun h => hy1' h.1⟩

end Tensor

end HellyCapacity
