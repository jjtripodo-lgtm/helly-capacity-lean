module
public import HellyCapacity.Basic
@[expose] public section




open Finset

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace HellyCapacity

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Row neighbourhood `N_K(x)`. -/
def nbhd (K : α → β → Prop) (x : α) : Finset β := univ.filter (K x)

/-- `N_K(x)` is an inclusion-minimal element of `{N_K(x') : x' ∈ X}`. -/
def IsMinRow (K : α → β → Prop) (x : α) : Prop :=
  ∀ x', nbhd K x' ⊆ nbhd K x → nbhd K x' = nbhd K x

/-- `S` contains exactly one representative row for each inclusion-minimal neighbourhood. -/
structure IsRowClutterRep (K : α → β → Prop) (S : Finset α) : Prop where
  minimal : ∀ s ∈ S, IsMinRow K s
  complete : ∀ x, IsMinRow K x → ∃ s ∈ S, nbhd K s = nbhd K x
  unique : ∀ s ∈ S, ∀ s' ∈ S, nbhd K s = nbhd K s' → s = s'

/-- The row clutter `cl(K) = K ∩ (S × Y)`, as a relation on the subtype `S`. -/
def clRel (K : α → β → Prop) (S : Finset α) : S → β → Prop := fun s y => K s.1 y

variable {K : α → β → Prop}

theorem mem_nbhd {x : α} {y : β} : y ∈ nbhd K x ↔ K x y := by simp [nbhd]

/-- Every row neighbourhood contains an inclusion-minimal one. -/
theorem exists_minRow_le (x : α) : ∃ x', IsMinRow K x' ∧ nbhd K x' ⊆ nbhd K x := by
  obtain ⟨x', hx'mem, hx'min⟩ := exists_min_image (univ.filter fun z => nbhd K z ⊆ nbhd K x)
    (fun z => (nbhd K z).card) ⟨x, mem_filter.2 ⟨mem_univ _, subset_refl _⟩⟩
  have hx'x := (mem_filter.1 hx'mem).2
  refine ⟨x', fun z hz => ?_, hx'x⟩
  have := hx'min z (mem_filter.2 ⟨mem_univ _, hz.trans hx'x⟩)
  exact eq_of_subset_of_card_le hz this

/-- A valid choice of representatives exists. -/
theorem exists_rowClutterRep (K : α → β → Prop) : ∃ S, IsRowClutterRep K S := by
  let T : Finset (Finset β) := (univ.filter (IsMinRow K)).image (nbhd K)
  have hT : ∀ E ∈ T, ∃ x, IsMinRow K x ∧ nbhd K x = E := fun E hE => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hE
    exact ⟨x, (mem_filter.1 hx).2, rfl⟩
  let rep : T → α := fun E => (hT E.1 E.2).choose
  have hrep : ∀ E : T, IsMinRow K (rep E) ∧ nbhd K (rep E) = E.1 :=
    fun E => (hT E.1 E.2).choose_spec
  refine ⟨univ.image rep, ⟨fun s hs => ?_, fun x hx => ?_, fun s hs s' hs' h => ?_⟩⟩
  · obtain ⟨E, -, rfl⟩ := mem_image.1 hs
    exact (hrep E).1
  · let E : T := ⟨nbhd K x, mem_image.2 ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩⟩
    exact ⟨rep E, mem_image.2 ⟨E, mem_univ _, rfl⟩, (hrep E).2⟩
  · obtain ⟨E, -, rfl⟩ := mem_image.1 hs
    obtain ⟨E', -, rfl⟩ := mem_image.1 hs'
    have : E = E' := Subtype.ext (by rw [← (hrep E).2, ← (hrep E').2, h])
    rw [this]

variable {S : Finset α}

/-- Every row is dominated by a representative: `N(s) ⊆ N(x)` for some `s ∈ S`. -/
theorem IsRowClutterRep.exists_le (hS : IsRowClutterRep K S) (x : α) :
    ∃ s ∈ S, nbhd K s ⊆ nbhd K x := by
  obtain ⟨x', hx', hle⟩ := exists_minRow_le (K := K) x
  obtain ⟨s, hs, hseq⟩ := hS.complete x' hx'
  exact ⟨s, hs, hseq ▸ hle⟩

/-- `cl(K)` is clutter-reduced. -/
theorem IsRowClutterRep.clutterReduced (hS : IsRowClutterRep K S) :
    ClutterReduced (clRel K S) := by
  intro s s' hne
  by_contra h
  simp only [clRel, not_exists, not_and, not_not] at h
  have hsub : nbhd K s.1 ⊆ nbhd K s'.1 := fun y hy => mem_nbhd.2 (h y (mem_nbhd.1 hy))
  have heq := hS.minimal s'.1 s'.2 s.1 hsub
  exact hne (Subtype.ext (hS.unique _ s.2 _ s'.2 heq))

/-- `cl(K)` has no empty row when `K` has none. -/
theorem noEmptyRow_clRel (hK : NoEmptyRow K) : NoEmptyRow (clRel K S) := fun s => hK s.1

/-- `X_min` is nonempty when `X` is. -/
theorem IsRowClutterRep.nonempty [Nonempty α] (hS : IsRowClutterRep K S) : Nonempty S := by
  obtain ⟨s, hs, -⟩ := hS.exists_le (Classical.arbitrary α)
  exact ⟨⟨s, hs⟩⟩

/-- Lemma 0.1 (3): `C ⊆ Y^N` is an inclusion-minimal cover of `K^{⊗N}` iff it is one of
`cl(K)^{⊗N}`. -/
theorem IsRowClutterRep.isMinimalCover_iff (hS : IsRowClutterRep K S) (N : ℕ)
    (C : Finset (Fin N → β)) :
    IsMinimalCover (tensorPow K N) C ↔ IsMinimalCover (tensorPow (clRel K S) N) C := by
  choose ρ hρS hρ using hS.exists_le
  -- `lower x` is a representative word whose neighbourhood is contained in that of `x`
  let lower : (Fin N → α) → (Fin N → S) := fun x t => ⟨ρ (x t), hρS (x t)⟩
  have hlower : ∀ x y, tensorPow (clRel K S) N (lower x) y → tensorPow K N x y :=
    fun x y h t => mem_nbhd.1 (hρ (x t) (mem_nbhd.2 (h t)))
  have hlift : ∀ (z : Fin N → S) y,
      tensorPow (clRel K S) N z y ↔ tensorPow K N (fun t => (z t).1) y := fun _ _ => Iff.rfl
  have hcov : IsCover (tensorPow K N) C ↔ IsCover (tensorPow (clRel K S) N) C := by
    constructor
    · intro h z
      exact h (fun t => (z t).1)
    · intro h x
      obtain ⟨c, hc, hxc⟩ := h (lower x)
      exact ⟨c, hc, hlower x c hxc⟩
  constructor
  · rintro ⟨hC, hpriv⟩
    refine ⟨hcov.1 hC, fun c hc => ?_⟩
    obtain ⟨w, -, hw⟩ := hpriv c hc
    obtain ⟨c'', hc'', hwc''⟩ := hcov.1 hC (lower w)
    have hc''c := hw c'' hc'' (hlower w c'' hwc'')
    subst hc''c
    exact ⟨lower w, hwc'', fun c' hc' h' => hw c' hc' (hlower w c' h')⟩
  · rintro ⟨hC, hpriv⟩
    refine ⟨hcov.2 hC, fun c hc => ?_⟩
    obtain ⟨z, hzc, hz⟩ := hpriv c hc
    exact ⟨fun t => (z t).1, (hlift z c).1 hzc, fun c' hc' h' => hz c' hc' ((hlift z c').2 h')⟩

/-- Lemma 0.1 (3): `h_N(K) = h_N(cl K)` for every `N`. -/
theorem IsRowClutterRep.hN_eq (hS : IsRowClutterRep K S) (N : ℕ) :
    hN K N = hN (clRel K S) N := by
  simp only [hN, hNum]
  congr 1
  ext C
  simp only [mem_filter, mem_univ, true_and]
  exact hS.isMinimalCover_iff N C

end HellyCapacity
