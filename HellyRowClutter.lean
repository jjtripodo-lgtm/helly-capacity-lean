module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Logic.Function.Basic
@[expose] public section



namespace HellyRowClutter

variable {X Y I P : Type*}

def RowLE (R : X → Y → Prop) (x z : X) : Prop := ∀ y, R x y → R z y

def CofinalRows (R : X → Y → Prop) (ρ : I → X) : Prop :=
  ∀ x, ∃ i, RowLE R (ρ i) x

def Tensor (P : Type*) (R : X → Y → Prop) (x : P → X) (y : P → Y) : Prop :=
  ∀ p, R (x p) (y p)

def Cover (R : X → Y → Prop) (C : Finset Y) : Prop :=
  ∀ x, ∃ y ∈ C, R x y

def MinimalCover (R : X → Y → Prop) (C : Finset Y) : Prop :=
  Cover R C ∧ ∀ B ⊂ C, ¬ Cover R B

theorem tensor_cover_iff_cofinal (R : X → Y → Prop) (ρ : I → X)
    (hc : CofinalRows R ρ) (C : Finset (P → Y)) :
    Cover (Tensor P R) C ↔ Cover (Tensor P (fun i y => R (ρ i) y)) C := by
  classical
  constructor
  · intro h z
    exact h (ρ ∘ z)
  · intro h x
    let z : P → I := fun p => Classical.choose (hc (x p))
    have hz (p : P) : RowLE R (ρ (z p)) (x p) := Classical.choose_spec (hc (x p))
    obtain ⟨y,hy,hr⟩ := h z
    exact ⟨y,hy,fun p => hz p (y p) (hr p)⟩

theorem tensor_minimal_cover_iff_cofinal (R : X → Y → Prop) (ρ : I → X)
    (hc : CofinalRows R ρ) (C : Finset (P → Y)) :
    MinimalCover (Tensor P R) C ↔
      MinimalCover (Tensor P (fun i y => R (ρ i) y)) C := by
  constructor
  · intro h
    exact ⟨(tensor_cover_iff_cofinal R ρ hc C).mp h.1,
      fun B hB hcov => h.2 B hB ((tensor_cover_iff_cofinal R ρ hc B).mpr hcov)⟩
  · intro h
    exact ⟨(tensor_cover_iff_cofinal R ρ hc C).mpr h.1,
      fun B hB hcov => h.2 B hB ((tensor_cover_iff_cofinal R ρ hc B).mp hcov)⟩

def MinimalRow (R : X → Y → Prop) (x : X) : Prop :=
  ∀ z, RowLE R z x → RowLE R x z

section Neighbors
variable [Fintype Y]

noncomputable def neighbors (R : X → Y → Prop) (x : X) : Finset Y := by
  classical
  exact Finset.univ.filter fun y => R x y

theorem mem_neighbors (R : X → Y → Prop) (x : X) (y : Y) :
    y ∈ neighbors R x ↔ R x y := by
  classical
  simp [neighbors]

theorem row_le_iff_subset (R : X → Y → Prop) (x z : X) :
    RowLE R x z ↔ neighbors R x ⊆ neighbors R z := by
  constructor
  · intro h y hy
    exact (mem_neighbors R z y).mpr (h _ ((mem_neighbors R x y).mp hy))
  · intro h y hy
    exact (mem_neighbors R z y).mp (h ((mem_neighbors R x y).mpr hy))

/-- No finiteness of the set of original rows is needed: neighborhood
cardinalities are bounded because Y is finite. -/
theorem exists_minimal_row_below (R : X → Y → Prop) (x : X) :
    ∃ z, MinimalRow R z ∧ RowLE R z x := by
  classical
  let admissible (n : ℕ) : Prop :=
    ∃ z : X, RowLE R z x ∧ (neighbors R z).card = n
  have hn : ∃ n, admissible n := ⟨(neighbors R x).card, x, fun _ h => h, rfl⟩
  obtain ⟨z,hzx,hz⟩ := Nat.find_spec hn
  refine ⟨z,?_,hzx⟩
  intro w hwz
  have hwx : RowLE R w x := fun y hy => hzx y (hwz y hy)
  have hc : Nat.find hn ≤ (neighbors R w).card := Nat.find_min' hn ⟨w,hwx,rfl⟩
  have hsub : neighbors R w ⊆ neighbors R z := (row_le_iff_subset R w z).mp hwz
  have heq : neighbors R w = neighbors R z :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hz]; exact hc)
  exact (row_le_iff_subset R z w).mpr (by rw [heq])

/-- Canonical row set: one point for each distinct minimal neighborhood,
not one point for each duplicate original row. -/
def Clutter (R : X → Y → Prop) :=
  {S : Finset Y // ∃ x, MinimalRow R x ∧ neighbors R x = S}

noncomputable def represent (R : X → Y → Prop) (a : Clutter R) : X :=
  Classical.choose a.2

theorem represent_minimal (R : X → Y → Prop) (a : Clutter R) :
    MinimalRow R (represent R a) := (Classical.choose_spec a.2).1

theorem represent_neighbors (R : X → Y → Prop) (a : Clutter R) :
    neighbors R (represent R a) = a.1 := (Classical.choose_spec a.2).2

theorem represent_cofinal (R : X → Y → Prop) : CofinalRows R (represent R) := by
  intro x
  obtain ⟨z,hz,hzx⟩ := exists_minimal_row_below R x
  let a : Clutter R := ⟨neighbors R z,z,hz,rfl⟩
  refine ⟨a,?_⟩
  intro y hy
  apply hzx
  apply (mem_neighbors R z y).mp
  have hr : y ∈ neighbors R (represent R a) := (mem_neighbors R (represent R a) y).mpr hy
  simpa only [represent_neighbors R a] using hr

def reduced (R : X → Y → Prop) (a : Clutter R) (y : Y) : Prop :=
  R (represent R a) y

theorem reduced_antichain (R : X → Y → Prop) (a b : Clutter R)
    (h : RowLE (reduced R) a b) : a = b := by
  have hr : RowLE R (represent R a) (represent R b) := h
  have hs := (row_le_iff_subset R (represent R a) (represent R b)).mp hr
  have ht := (row_le_iff_subset R (represent R b) (represent R a)).mp
    (represent_minimal R b _ hr)
  apply Subtype.ext
  rw [← represent_neighbors R a, ← represent_neighbors R b]
  exact Finset.Subset.antisymm hs ht

theorem tensor_clutter_minimal_cover (R : X → Y → Prop) (C : Finset (P → Y)) :
    MinimalCover (Tensor P R) C ↔ MinimalCover (Tensor P (reduced R)) C :=
  tensor_minimal_cover_iff_cofinal R (represent R) (represent_cofinal R) C

theorem tensor_clutter_cardinality_spectrum (R : X → Y → Prop) :
    {n : ℕ | ∃ C : Finset (P → Y), MinimalCover (Tensor P R) C ∧ C.card = n} =
    {n : ℕ | ∃ C : Finset (P → Y), MinimalCover (Tensor P (reduced R)) C ∧ C.card = n} := by
  ext n
  constructor
  · rintro ⟨C,hC,h⟩
    exact ⟨C,(tensor_clutter_minimal_cover R C).mp hC,h⟩
  · rintro ⟨C,hC,h⟩
    exact ⟨C,(tensor_clutter_minimal_cover R C).mpr hC,h⟩

end Neighbors

section Dependent
variable {A B : P → Type*}

def TensorDep (R : ∀ p, A p → B p → Prop) (x : ∀ p, A p) (y : ∀ p, B p) : Prop :=
  ∀ p, R p (x p) (y p)

/-- The heterogeneous tensor result: nonempty source neighborhoods are what
permit one prescribed coordinate and arbitrary choices on all other sites. -/
theorem tensor_antichain (R : ∀ p, A p → B p → Prop)
    (hne : ∀ p x, ∃ y, R p x y)
    (hanti : ∀ p (x z : A p), RowLE (R p) x z → x = z)
    (x z : ∀ p, A p) (h : RowLE (TensorDep R) x z) : x = z := by
  classical
  let w₀ : ∀ p, B p := fun p => Classical.choose (hne p (x p))
  have hw₀ (p : P) : R p (x p) (w₀ p) := Classical.choose_spec (hne p (x p))
  funext p
  apply hanti p
  intro y hy
  let w : ∀ s, B s := Function.update w₀ p y
  have hw : TensorDep R x w := by
    intro s
    by_cases he : s = p
    · subst s
      simpa only [w, Function.update_self] using hy
    · simpa only [w, Function.update_of_ne he] using hw₀ s
  have hz := h w hw p
  simpa only [w, Function.update_self] using hz

end Dependent

/-- In particular, tensor powers of the canonical clutter are antichains
provided the base relation has no empty original row. -/
theorem tensor_reduced_antichain [Fintype Y] (R : X → Y → Prop)
    (hne : ∀ x, ∃ y, R x y) (x z : P → Clutter R)
    (h : RowLE (Tensor P (reduced R)) x z) : x = z :=
  tensor_antichain (A := fun _ : P => Clutter R) (B := fun _ : P => Y)
    (fun _ => reduced R) (fun _ a => hne (represent R a))
    (fun _ a b => reduced_antichain R a b) x z h

#print axioms tensor_cover_iff_cofinal
#print axioms exists_minimal_row_below
#print axioms tensor_clutter_cardinality_spectrum
#print axioms tensor_antichain
end HellyRowClutter
