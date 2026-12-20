module
public import HellyMetricDictionary
@[expose] public section



namespace HellyMetricDictionary

theorem minimalCover_lift_image {X C B : Type*}
    (realize : C → B) (test : X → B → Prop) (E : Finset B)
    (hE : HellyCapacity.IsMinimalCover test E)
    (hr : ∀ b ∈ E, ∃ c, realize c = b) :
    ∃ D : Finset C, HellyCapacity.IsMinimalCover (fun x c => test x (realize c)) D ∧
      D.card = E.card := by
  classical
  let pick (b : {b : B // b ∈ E}) : C := Classical.choose (hr b.val b.property)
  have hp (b : {b : B // b ∈ E}) : realize (pick b) = b.val :=
    Classical.choose_spec (hr b.val b.property)
  let emb : {b : B // b ∈ E} ↪ C :=
    ⟨pick,fun b b' h => Subtype.ext ((hp b).symm.trans ((congrArg realize h).trans (hp b')))⟩
  let D := E.attach.map emb
  have hmem (b : {b : B // b ∈ E}) : pick b ∈ D :=
    Finset.mem_map.mpr ⟨b,Finset.mem_attach _ _,rfl⟩
  refine ⟨D,⟨?_,?_⟩,by simp [D]⟩
  · intro x
    obtain ⟨b,hb,hxb⟩ := hE.1 x
    refine ⟨pick ⟨b,hb⟩, hmem ⟨b,hb⟩,?_⟩
    change test x (realize (pick ⟨b,hb⟩))
    rw [hp]
    exact hxb
  · intro c hc
    obtain ⟨b,_,hbc⟩ := Finset.mem_map.mp hc
    change pick b = c at hbc
    subst c
    obtain ⟨x,hxb,hpriv⟩ := hE.2 b.val b.property
    refine ⟨x,?_,?_⟩
    · change test x (realize (pick b))
      rw [hp]
      exact hxb
    intro c' hc' hxc'
    obtain ⟨b',_,hbc'⟩ := Finset.mem_map.mp hc'
    change pick b' = c' at hbc'
    subst c'
    change test x (realize (pick b')) at hxc'
    rw [hp] at hxc'
    exact congrArg pick (Subtype.ext (hpriv b'.val b'.property hxc'))

abbrev Realized (realize : C → B) := Set.range realize

def realizedColumn {C B : Type*} (realize : C → B) (c : C) : Realized realize :=
  ⟨realize c, ⟨c,rfl⟩⟩

/-- Quotienting deterministic duplicate columns does not change maximal
minimal-cover size. The ambient ball type B can be arbitrary. We count only
its actual image, with the finite instances explicit. No coverability premise
is necessary: both maxima are zero if no cover exists. -/
theorem hNum_eq_realized_range {X C B : Type*} [Fintype X] [Fintype C]
    (realize : C → B) (test : X → B → Prop) [Fintype (Realized realize)] :
    HellyCapacity.hNum (fun x c => test x (realize c)) =
      HellyCapacity.hNum (fun x (b : Realized realize) => test x b.val) := by
  classical
  apply le_antisymm
  · unfold HellyCapacity.hNum
    apply Finset.sup_le
    intro D hD
    have hd := (Finset.mem_filter.mp hD).2
    obtain ⟨hE,hcard⟩ := minimalCover_realization_image (realizedColumn realize)
      (fun x (b : Realized realize) => test x b.val) D hd
    exact hcard.symm.le.trans (HellyCapacity.le_hNum hE)
  · unfold HellyCapacity.hNum
    apply Finset.sup_le
    intro E hE
    have he := (Finset.mem_filter.mp hE).2
    have hr (b : Realized realize) (_ : b ∈ E) : ∃ c, realizedColumn realize c = b := by
      obtain ⟨c,hc⟩ := b.property
      exact ⟨c,Subtype.ext hc⟩
    obtain ⟨D,hD,hcard⟩ := minimalCover_lift_image (realizedColumn realize)
      (fun x (b : Realized realize) => test x b.val) E he hr
    exact hcard.symm.le.trans (HellyCapacity.le_hNum hD)

end HellyMetricDictionary

#print axioms HellyMetricDictionary.minimalCover_lift_image
#print axioms HellyMetricDictionary.hNum_eq_realized_range
