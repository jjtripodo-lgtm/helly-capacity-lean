module
public import HellyCubelikeFits
@[expose] public section



namespace HellyCubelikeWalsh
open HellyCubelikeFits
open scoped BigOperators

def connected (weights : Array Nat) (s : Vertex) : Bool :=
  decide (s ≠ 0) && (digit weights 0 s == 0)

def sign (w s : Vertex) : Int :=
  if (∑ i : Fin 5, if (Nat.testBit w.val i.val && Nat.testBit s.val i.val) then 1 else 0 : Nat) % 2 = 0
  then 1 else -1

def walsh (weights : Array Nat) (w : Vertex) : Int :=
  ∑ s : Vertex, if connected weights s then sign w s else 0

def mult (weights : Array Nat) (j : Int) : Nat :=
  ((List.range 32).attach.filter
    (fun w => walsh weights ⟨w.val, List.mem_range.mp w.property⟩ == j)).length

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem gamma6_walsh :
    mult table6 19 = 1 ∧ mult table6 3 = 9 ∧
    mult table6 (-1) = 16 ∧ mult table6 (-5) = 6 := by decide

theorem gamma10_walsh :
    mult table10 19 = 1 ∧ mult table10 3 = 9 ∧
    mult table10 (-1) = 16 ∧ mult table10 (-5) = 6 := by decide

#print axioms gamma6_walsh
#print axioms gamma10_walsh
end HellyCubelikeWalsh
