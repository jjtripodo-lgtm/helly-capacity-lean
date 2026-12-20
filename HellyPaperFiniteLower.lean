module
public import HellyClutterMultinomialCompletion
public import HellyShrikhandeRookFinite
public import Mathlib.Data.Fintype.Pi
@[expose] public section



namespace HellyPaperFiniteLower
open scoped BigOperators
open HellyClutterArbitraryQuota
open HellyProtectedPrune
open HellyShrikhandeRook

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Vertex := Fin 16

def shrRel (x y : Vertex) : Prop := shrFar x.val y.val = true
def rookRel (x y : Vertex) : Prop := rookFar x.val y.val = true

def shrReceiver (i : Fin 6) : Vertex :=
  ⟨(receiver.getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩

def shrCenter (i : Fin 6) : Vertex :=
  ⟨(center.getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩

theorem shr_diag : ∀ i : Fin 6, shrRel (shrReceiver i) (shrCenter i) := by
  unfold shrRel
  decide

theorem shr_lower : ∀ i j : Fin 6, shrRel (shrReceiver i) (shrCenter j) → j.val ≤ i.val := by
  unfold shrRel
  decide

def shrTemplate : LowerTriangular shrRel 6 := ⟨shrReceiver,shrCenter,shr_diag,shr_lower⟩

theorem shr_neigh : ∀ x : Vertex, ∃ y : Vertex, shrRel x y := by
  unfold shrRel
  decide

theorem shr_sep : ∀ x z : Vertex, x ≠ z → ∃ y : Vertex, shrRel x y ∧ ¬ shrRel z y := by
  unfold shrRel
  decide

theorem shrClutter : ClutterReduced shrRel := ⟨shr_neigh,shr_sep⟩

theorem shr_power_minimal_cover_lower (m : ℕ) :
    ∃ D : Finset (Fin (6*m) → Vertex),
      Covers (TensorPow shrRel (6*m)) D ∧
      (∀ B : Finset (Fin (6*m) → Vertex), B ⊂ D → ¬ Covers (TensorPow shrRel (6*m)) B) ∧
      (6*m).factorial / m.factorial^6 ≤ D.card := by
  let q : Fin 6 → ℕ := fun _ => m
  have hM : (∑ i : Fin 6, q i) = 6*m := by simp [q]
  obtain ⟨D,hcov,hmin,_,hcard⟩ := safe_column_multinomial_completion shrClutter shrTemplate q hM
  exact ⟨D,hcov,hmin,by simpa [q] using hcard⟩

def rookCenter (i : Fin 4) : Vertex :=
  ⟨(([0,1,4,5] : List Nat).getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩

def rookReceiver (i : Fin 4) : Vertex :=
  ⟨(([5,4,1,0] : List Nat).getD i.val 0) % 16, Nat.mod_lt _ (by decide)⟩

theorem rook_base_cover : ∀ x : Vertex, ∃ i : Fin 4, rookRel x (rookCenter i) := by
  unfold rookRel
  decide

theorem rook_private : ∀ i j : Fin 4, rookRel (rookReceiver i) (rookCenter j) ↔ i = j := by
  unfold rookRel
  decide

theorem rook_center_inj : Function.Injective rookCenter := by
  have h : ∀ i j : Fin 4, rookCenter i = rookCenter j → i = j := by decide
  intro i j
  exact h i j

/-- The literal four-center word-box gives the lower bound for every n.
Its witnesses are the coordinatewise opposite corners, not balanced quotas. -/
theorem rook_power_minimal_cover_lower (n : ℕ) :
    ∃ D : Finset (Fin n → Vertex),
      Covers (TensorPow rookRel n) D ∧
      (∀ B : Finset (Fin n → Vertex), B ⊂ D → ¬ Covers (TensorPow rookRel n) B) ∧
      D.card = 4^n := by
  classical
  let c (a : Fin n → Fin 4) : Fin n → Vertex := rookCenter ∘ a
  let w (a : Fin n → Fin 4) : Fin n → Vertex := rookReceiver ∘ a
  let D : Finset (Fin n → Vertex) := Finset.univ.image c
  have cmem (a : Fin n → Fin 4) : c a ∈ D :=
    Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  have hcov : Covers (TensorPow rookRel n) D := by
    intro x
    let a (p : Fin n) := Classical.choose (rook_base_cover (x p))
    exact ⟨c a,cmem a,fun p => Classical.choose_spec (rook_base_cover (x p))⟩
  have hpriv : ∀ d ∈ D, PrivateIn (TensorPow rookRel n) D d := by
    intro d hd
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hd
    refine ⟨w a,fun p => (rook_private _ _).mpr rfl,?_⟩
    intro y hy hb
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
    have hh : a = b := funext fun p => (rook_private _ _).mp (hb p)
    exact congrArg c hh.symm
  refine ⟨D,hcov,?_,?_⟩
  · intro C hC hc
    obtain ⟨hsub,hnsub⟩ := Finset.ssubset_def.mp hC
    exact hnsub (protected_subset_of_subcover (TensorPow rookRel n) hsub hc hpriv)
  · have hinj : Function.Injective c := by
      intro a b h
      exact funext fun p => rook_center_inj (congrFun h p)
    change (Finset.univ.image c).card = 4^n
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    simp 

#print axioms shr_power_minimal_cover_lower
#print axioms rook_power_minimal_cover_lower
end HellyPaperFiniteLower
