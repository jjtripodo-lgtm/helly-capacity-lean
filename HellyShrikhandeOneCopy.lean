module
public import HellyCapacity.Basic
public import HellyShrikhandeOneCopyCertificates
@[expose] public section



namespace HellyShrikhandeOneCopy
open HellyCapacity
open HellyShrikhandeRook
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 0

abbrev Vertex := Fin 16
def shr (x y : Vertex) : Prop := shrFar x.val y.val = true

def smallCover : Finset Vertex := {0,1,2,3}
theorem mem_smallCover : ∀ y : Vertex, y ∈ smallCover ↔ y.val ∈ [0,1,2,3] := by decide
theorem smallCover_card : smallCover.card = 4 := by decide

theorem smallCover_minimal : IsMinimalCover shr smallCover := by
  refine ⟨?_,?_⟩
  · intro x
    have h := List.all_eq_true.mp base_cover_four.2 x.val (by simp [V,x.isLt])
    obtain ⟨j,hj,hxj⟩ := List.any_eq_true.mp h
    have hlt : j < 16 := by
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by simpa using hj
      omega
    exact ⟨⟨j,hlt⟩,(mem_smallCover _).mpr hj,hxj⟩
  · intro c hc
    have h := List.all_eq_true.mp base_cover_four.1 c.val ((mem_smallCover c).mp hc)
    obtain ⟨i,hi,hh⟩ := List.any_eq_true.mp h
    have hlt : i < 16 := by simpa [V] using hi
    obtain ⟨hinc,hprivate⟩ := Bool.and_eq_true_iff.mp hh
    refine ⟨⟨i,hlt⟩,hinc,?_⟩
    intro d hd hhit
    have hbool := List.all_eq_true.mp hprivate d.val ((mem_smallCover d).mp hd)
    change shrFar i d.val = true at hhit
    have he : c.val = d.val := by simpa [hhit] using hbool
    exact Fin.ext he.symm

theorem four_le_hNum : 4 ≤ hNum shr := by
  simpa only [smallCover_card] using le_hNum smallCover_minimal

def translate (z x : Vertex) : Vertex :=
  ⟨4*((4+x.val/4-z.val/4)%4)+((4+x.val%4-z.val%4)%4), by omega⟩

theorem translate_self : ∀ z : Vertex, translate z z = 0 := by decide
theorem translate_injective (z : Vertex) : Function.Injective (translate z) := by
  have h : ∀ z x y : Vertex, translate z x = translate z y → x = y := by decide
  intro x y hxy
  exact h z x y hxy

theorem translate_far :
    ∀ z x y : Vertex, shrFar (translate z x).val (translate z y).val = shrFar x.val y.val := by decide

theorem mem_positive_table (j : ℕ) :
    j ∈ V.drop 1 ↔ 0 < j ∧ j < 16 := by
  change j ∈ [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] ↔ _
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  omega

theorem sublist_in_combinations {l t : List ℕ} (h : List.Sublist l t) :
    l ∈ combinations l.length t := by
  induction h with
  | slnil => simp [combinations]
  | @cons l t a h ih =>
    cases l with
    | nil => simp [combinations]
    | cons b l =>
      change b::l ∈ (combinations l.length t).map (fun ys => a::ys) ++
        combinations (l.length+1) t
      exact List.mem_append.mpr (Or.inr ih)
  | @cons_cons l t a h ih =>
    change a::l ∈ (combinations l.length t).map (fun ys => a::ys) ++
      combinations (l.length+1) t
    exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨l,ih,rfl⟩))

/-- Canonical induced matchings larger than four would translate and restrict
to a five-center input explicitly excluded by the checked Boolean certificate. -/
theorem mNum_le_four : mNum shr ≤ 4 := by
  classical
  by_contra hno
  have hk : 5 ≤ mNum shr := Nat.succ_le_of_lt (Nat.lt_of_not_ge hno)
  obtain ⟨r,c,hmatch⟩ := exists_matching_mNum (R := shr)
  let emb (i : Fin 5) : Fin (mNum shr) := ⟨i.val,i.isLt.trans_le hk⟩
  let z := c (emb 0)
  let r₅ (i : Fin 5) := translate z (r (emb i))
  let c₅ (i : Fin 5) := translate z (c (emb i))
  have hfive (i j : Fin 5) : shrFar (r₅ i).val (c₅ j).val = true ↔ i = j := by
    change shrFar (translate z (r (emb i))).val (translate z (c (emb j))).val = true ↔ i = j
    rw [translate_far]
    exact (hmatch (emb i) (emb j)).trans
      ⟨fun e => by
        apply Fin.ext
        exact congrArg (fun u : Fin (mNum shr) => u.val) e,congrArg emb⟩
  have hinj : Function.Injective (fun i : Fin 5 => (c₅ i).val) := by
    intro i j he
    have h := (hfive i i).mpr rfl
    change (c₅ i).val = (c₅ j).val at he
    rw [he] at h
    exact (hfive i j).mp h
  let C : Finset ℕ := Finset.univ.image (fun i : Fin 5 => (c₅ i).val)
  have hC : C.card = 5 := by
    simp [C,Finset.card_image_of_injective _ hinj]
  have hzC : 0 ∈ C := by
    apply Finset.mem_image.mpr
    refine ⟨0,Finset.mem_univ _,?_⟩
    simp [c₅,z,translate_self]
  have hbound (i : ℕ) (hi : i ∈ C) : i < 16 := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hi
    exact (c₅ j).isLt
  let tail := (V.drop 1).filter (fun j => decide (j ∈ C))
  have htailSet : tail.toFinset = C.erase 0 := by
    ext j
    simp only [tail,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,
      mem_positive_table,Finset.mem_erase]
    constructor
    · rintro ⟨⟨hj,_⟩,hc⟩
      exact ⟨Nat.ne_of_gt hj,hc⟩
    · rintro ⟨hj,hc⟩
      exact ⟨⟨Nat.pos_of_ne_zero hj,hbound j hc⟩,hc⟩
  have hnd : tail.Nodup := List.Nodup.filter _ (by decide : (V.drop 1).Nodup)
  have htailCard : tail.length = 4 := by
    rw [← List.toFinset_card_of_nodup hnd, htailSet, Finset.card_erase_of_mem hzC, hC]
  have henum : tail ∈ combinations 4 (V.drop 1) := by
    have hh := sublist_in_combinations (List.filter_sublist (p := fun j => decide (j ∈ C))
      (l := V.drop 1))
    change tail ∈ combinations tail.length (V.drop 1) at hh
    rw [htailCard] at hh
    exact hh
  have mem_word (d : ℕ) : d ∈ 0::tail ↔ d ∈ C := by
    have hm : d ∈ tail ↔ d ∈ C.erase 0 := by
      rw [← htailSet]
      exact List.mem_toFinset.symm
    rw [List.mem_cons,hm,Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨_,h⟩)
      · exact hzC
      · exact h
    · intro h
      by_cases he : d = 0
      · exact .inl he
      · exact .inr ⟨he,h⟩
  have hgood : isPrivate (0::tail) = true := by
    apply List.all_eq_true.mpr
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ((mem_word y).mp hy)
    apply List.any_eq_true.mpr
    refine ⟨(r₅ i).val,by simp [V,(r₅ i).isLt],Bool.and_eq_true_iff.mpr ⟨(hfive i i).mpr rfl,?_⟩⟩
    apply List.all_eq_true.mpr
    intro d hd
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ((mem_word d).mp hd)
    by_cases hij : i = j
    · subst j
      simp
    · have hh : shrFar (r₅ i).val (c₅ j).val ≠ true := fun he => hij ((hfive i j).mp he)
      have hf : shrFar (r₅ i).val (c₅ j).val = false := by
        cases h : shrFar (r₅ i).val (c₅ j).val <;> simp_all
      simp [hf]
  have hbad := List.all_eq_true.mp no_private_five_through_zero tail henum
  simp [hgood] at hbad

theorem hNum_eq_four : hNum shr = 4 :=
  Nat.le_antisymm ((hNum_le_mNum (R := shr)).trans mNum_le_four) four_le_hNum

theorem mNum_eq_four : mNum shr = 4 :=
  Nat.le_antisymm mNum_le_four (four_le_hNum.trans (hNum_le_mNum (R := shr)))

#print axioms four_le_hNum
#print axioms mNum_le_four
#print axioms hNum_eq_four
#print axioms mNum_eq_four
end HellyShrikhandeOneCopy
