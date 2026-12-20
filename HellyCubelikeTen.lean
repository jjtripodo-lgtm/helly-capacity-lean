module
public import HellyCubelikeFits
public import HellyCapacity.Theorem1
@[expose] public section



namespace HellyCubelikeTen
open HellyCapacity HellyCubelikeFits
open scoped BigOperators

def rr : Array Nat := #[9,10,4,1,3,2,16,0,8,11]
def cc : Array Nat := #[8,11,0,16,2,3,1,4,9,10]

theorem rr_lt : ∀ i : Fin 10, rr.getD i.val 0 < 32 := by decide
theorem cc_lt : ∀ i : Fin 10, cc.getD i.val 0 < 32 := by decide

def r (i : Fin 10) : Vertex := ⟨rr.getD i.val 0, rr_lt i⟩
def c (i : Fin 10) : Vertex := ⟨cc.getD i.val 0, cc_lt i⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gamma10_nonempty : NoEmptyRow gamma10 := by
  unfold NoEmptyRow
  decide

theorem gamma10_clutter : ClutterReduced gamma10 := by
  unfold ClutterReduced
  decide

theorem gamma10_template : IsLowerTriangular gamma10 r c := by
  unfold IsLowerTriangular
  decide

theorem gamma10_CH_ge : (10 : ℝ) ≤ CH gamma10 := by
  exact natCast_le_CH_of_template gamma10_nonempty gamma10_clutter gamma10_template

theorem gamma10_CH_le : CH gamma10 ≤ (10 : ℝ) := by
  unfold CH capacity
  apply ciSup_le
  intro n
  unfold root
  have h : (hN gamma10 (n+1) : ℝ) ≤ (10 : ℝ)^(n+1) := by
    exact_mod_cast gamma10_upper (n+1)
  calc
    _ ≤ ((10 : ℝ)^(n+1)) ^ (((n+1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = (10 : ℝ) := Real.pow_rpow_inv_natCast (by norm_num) (Nat.succ_ne_zero n)

theorem gamma10_CH_eq : CH gamma10 = (10 : ℝ) :=
  le_antisymm gamma10_CH_le gamma10_CH_ge

#print axioms gamma10_nonempty
#print axioms gamma10_clutter
#print axioms gamma10_template
#print axioms gamma10_CH_eq
end HellyCubelikeTen
