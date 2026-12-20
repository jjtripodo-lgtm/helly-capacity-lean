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

section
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

def root (u : ℕ → ℕ) (n : ℕ) : ℝ := (u n : ℝ) ^ ((n : ℝ)⁻¹)

/-- The capacity `sup_{N ≥ 1} u_N^{1/N}`. -/
def capacity (u : ℕ → ℕ) : ℝ := ⨆ n : ℕ, root u (n + 1)

end

section
open Filter Topology
variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `𝒞_H(K) = lim h_N(K)^{1/N}`. -/
def CH (K : X → Y → Prop) : ℝ := capacity (hN K)
/-- `𝓜(K) = lim m_N(K)^{1/N}`. -/
def MM (K : X → Y → Prop) : ℝ := capacity (mN K)
/-- `𝒯(K) = lim t_N(K)^{1/N}`. -/
def TT (K : X → Y → Prop) : ℝ := capacity (tN K)

variable {K : X → Y → Prop}
open Nat

theorem clutter_equivalence [Nonempty X] (hK : NoEmptyRow K) {S : Finset X}
    (hS : IsRowClutterRep K S) :
    CH K = MM (clRel K S) ∧ MM (clRel K S) = TT (clRel K S) ∧
    Tendsto (fun N : ℕ => (hN K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) ∧
    Tendsto (fun N : ℕ => (mN (clRel K S) N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) ∧
    Tendsto (fun N : ℕ => (tN (clRel K S) N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) := by sorry

end

open Nat
variable {α β : Type*} [Fintype α] [Fintype β]

theorem lemma_1_1 {R : α → β → Prop} (hR : ClutterReduced R) {k : ℕ} {r : Fin k → α}
    {c : Fin k → β} (hT : IsLowerTriangular R r c) (m : Fin k → ℕ) :
    (∑ i, m i)! / ∏ i, (m i)! ≤ hNum (tensorPow R (∑ i, m i)) := by sorry

variable {X Y : Type*} [Fintype X] [Fintype Y] {K : X → Y → Prop}

theorem theorem_1_quantitative (hK0 : NoEmptyRow K) (hK : ClutterReduced K) {L k : ℕ}
    {rr : Fin k → (Fin L → X)} {cc : Fin k → (Fin L → Y)}
    (hT : IsLowerTriangular (tensorPow K L) rr cc) (m r : ℕ) :
    (k * m)! / (m !) ^ k * hN K 1 ^ r ≤ hN K (L * k * m + r) ∧
    k ^ (k * m) * hN K 1 ^ r ≤ (k * m + 1) ^ k * hN K (L * k * m + r) := by sorry

end HellyCapacity
