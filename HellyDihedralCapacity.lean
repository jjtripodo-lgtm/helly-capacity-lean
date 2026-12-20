module
public import HellyCanonicalFiniteBridge
public import HellyCapacity.Theorem1
public import Mathlib.Algebra.Field.ZMod
@[expose] public section



namespace HellyDihedralCapacity
open HellyCapacity HellyCoverUpperFit
open scoped BigOperators

abbrev Vertex := Fin 24
abbrev F5 := ZMod 5
instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def mulCode (x y : Nat) : Nat :=
  (x % 12 + (if x / 12 = 0 then y % 12 else 12 - y % 12)) % 12 +
    12 * Nat.xor (x / 12) (y / 12)

def entries : List (Nat × Nat) := [(1,1),(11,1),(12,2),(13,1),(15,1),(18,2)]

def digit (x y : Nat) : Nat :=
  ((entries.find? fun a => mulCode x a.1 == y).map Prod.snd).getD 0

def far (x y : Vertex) : Prop := digit x.val y.val ≠ 0
instance : DecidableRel far := fun x y => inferInstanceAs (Decidable (digit x.val y.val ≠ 0))

def piv : Array Nat := #[0,1,2,3,4,5,6,7,8,9,12,13,14]
def E : Array (Array Nat) := #[
  #[1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,2,1,4,4,0,4,2,1,4],
  #[0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,1,4,3,0,4,0,0,4,3],
  #[0,0,1,0,0,0,0,0,0,0,4,0,0,0,0,0,4,4,1,0,0,0,3,4],
  #[0,0,0,1,0,0,0,0,0,0,0,4,0,0,0,1,2,1,0,1,0,1,2,0],
  #[0,0,0,0,1,0,0,0,0,0,1,0,0,0,0,2,2,1,0,0,0,2,2,1],
  #[0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,4,0,0,0,0,0,4,0,0],
  #[0,0,0,0,0,0,1,0,0,0,4,0,0,0,0,3,3,1,1,0,1,3,3,1],
  #[0,0,0,0,0,0,0,1,0,0,0,4,0,0,0,4,1,1,0,1,0,0,1,1],
  #[0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,1,3,3,4,0,0,1,4,3],
  #[0,0,0,0,0,0,0,0,0,1,0,1,0,0,0,2,0,2,0,4,0,2,0,3],
  #[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,1,2,2,1,0,0,1,2,2],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,3,2,3,0,1,0,3,2,3],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,2,1,0,0,1,2,2,1]
]
def a (x : Vertex) (i : Fin 13) : F5 := digit x.val (piv.getD i.val 0)
def b (i : Fin 13) (y : Vertex) : F5 := (E.getD i.val #[]).getD y.val 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem fit_check :
    ∀ x y : Vertex, ((∑ i : Fin 13, a x i * b i y) ≠ 0) ↔ far x y := by decide

def fit : FitsWidth F5 far 13 where
  L := a
  V := b
  support := fit_check

theorem all_power_upper (N : ℕ) : hN far N ≤ 13^N := by
  unfold hN
  rw [← HellyCanonicalFiniteBridge.upper_eq_hNum]
  exact upperCoverNumber_tensor_bound fit N

theorem nonemptyRows : NoEmptyRow far := by
  unfold NoEmptyRow
  decide

theorem rowClutter : ClutterReduced far := by
  unfold ClutterReduced
  decide

def rtable : Array Nat := #[0,1,3,14,15,17,6,13,9,4,2,7,5]
def ctable : Array Nat := #[1,0,4,8,3,5,7,10,22,17,20,6,23]
theorem rtable_lt : ∀ i : Fin 13, rtable.getD i.val 0 < 24 := by decide
theorem ctable_lt : ∀ i : Fin 13, ctable.getD i.val 0 < 24 := by decide
def rr (i : Fin 13) : Vertex := ⟨rtable.getD i.val 0, rtable_lt i⟩
def cc (i : Fin 13) : Vertex := ⟨ctable.getD i.val 0, ctable_lt i⟩

theorem template13 : IsLowerTriangular far rr cc := by
  unfold IsLowerTriangular
  decide

theorem CH_eq_thirteen : CH far = (13 : ℝ) := by
  apply le_antisymm _ (natCast_le_CH_of_template nonemptyRows rowClutter template13)
  unfold CH capacity
  apply ciSup_le
  intro n
  unfold root
  have h : (hN far (n+1) : ℝ) ≤ (13 : ℝ)^(n+1) := by
    exact_mod_cast all_power_upper (n+1)
  calc
    _ ≤ ((13 : ℝ)^(n+1)) ^ (((n+1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = (13 : ℝ) := Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero n)

def coverEight : Finset Vertex := {0,1,2,3,6,7,8,9}
theorem coverEight_isMinimal : IsMinimalCover far coverEight := by
  unfold IsMinimalCover IsCover
  decide
theorem coverEight_card : coverEight.card = 8 := by decide

theorem hNum_at_least_eight : 8 ≤ hNum far := by
  simpa only [coverEight_card] using le_hNum coverEight_isMinimal

def mRows : Array Nat := #[12,19,20,21,22,6,8,10,5]
def mCols : Array Nat := #[0,1,2,3,10,12,14,16,17]
theorem mRows_lt : ∀ i : Fin 9, mRows.getD i.val 0 < 24 := by decide
theorem mCols_lt : ∀ i : Fin 9, mCols.getD i.val 0 < 24 := by decide
def mr (i : Fin 9) : Vertex := ⟨mRows.getD i.val 0, mRows_lt i⟩
def mc (i : Fin 9) : Vertex := ⟨mCols.getD i.val 0, mCols_lt i⟩
theorem nine_matching : IsInducedMatching far mr mc := by
  unfold IsInducedMatching
  decide

theorem mNum_at_least_nine : 9 ≤ mNum far := by
  simpa using le_mNum_of_matching nine_matching

#print axioms fit_check
#print axioms template13
#print axioms CH_eq_thirteen
#print axioms hNum_at_least_eight
#print axioms mNum_at_least_nine
end HellyDihedralCapacity
