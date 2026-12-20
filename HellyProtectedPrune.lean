module
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
@[expose] public section




namespace HellyProtectedPrune

variable {X Y : Type*} [DecidableEq Y]

def Covers (inc : X → Y → Prop) (E : Finset Y) : Prop :=
  ∀ x, ∃ y ∈ E, inc x y

def PrivateIn (inc : X → Y → Prop) (E : Finset Y) (c : Y) : Prop :=
  ∃ x, inc x c ∧ ∀ y ∈ E, inc x y → y = c

omit [DecidableEq Y] in
/-- A witness private in the original family protects its column in every subcover. -/
theorem protected_subset_of_subcover (inc : X → Y → Prop) {P E D : Finset Y}
    (hd : D ⊆ E) (hc : Covers inc D)
    (hp : ∀ c ∈ P, PrivateIn inc E c) : P ⊆ D := by
  intro c hcp
  obtain ⟨x, _, hx⟩ := hp c hcp
  obtain ⟨y, hy, hxy⟩ := hc x
  exact (hx y (hd hy) hxy) ▸ hy

omit [DecidableEq Y] in
/-- Choose a subcover of least cardinality. Every protected column is retained. -/
theorem exists_minimal_subcover_retaining (inc : X → Y → Prop) (E P : Finset Y)
    (hcover : Covers inc E) (hprivate : ∀ c ∈ P, PrivateIn inc E c) :
    ∃ D : Finset Y, D ⊆ E ∧ P ⊆ D ∧ Covers inc D ∧
      (∀ B : Finset Y, B ⊆ E → Covers inc B → D.card ≤ B.card) ∧
      (∀ B : Finset Y, B ⊂ D → ¬ Covers inc B) := by
  classical
  let good : Finset (Finset Y) := E.powerset.filter (Covers inc)
  have hEg : E ∈ good :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset_self E, hcover⟩
  obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image good Finset.card ⟨E, hEg⟩
  have hDE : D ⊆ E := Finset.mem_powerset.mp (Finset.mem_filter.mp hD).1
  have hcov : Covers inc D := (Finset.mem_filter.mp hD).2
  have hcard (B : Finset Y) (hBE : B ⊆ E) (hB : Covers inc B) : D.card ≤ B.card :=
    hmin B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBE, hB⟩)
  refine ⟨D, hDE, protected_subset_of_subcover inc hDE hcov hprivate, hcov, hcard, ?_⟩
  intro B hBD hB
  exact (Nat.not_lt_of_ge (hcard B ((Finset.ssubset_def.mp hBD).1.trans hDE) hB))
    (Finset.card_lt_card hBD)

#print axioms protected_subset_of_subcover
#print axioms exists_minimal_subcover_retaining

end HellyProtectedPrune
