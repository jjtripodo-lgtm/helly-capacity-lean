module
public import HellyCubelikeFits
@[expose] public section



namespace HellyCubelikeSix
open HellyCapacity HellyCubelikeFits

def C : Finset Vertex := {0,1,2,4,17,22}

theorem C_card : C.card = 6 := by decide

theorem C_good : IsMinimalCover gamma6 C := by
  unfold IsMinimalCover IsCover
  decide

def unwrap : (Fin 1 → Vertex) ≃ Vertex where
  toFun f := f 0
  invFun t := fun _ => t
  left_inv f := by
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    rw [hi]
  right_inv _ := rfl

theorem at_one : 6 ≤ hN gamma6 1 := by
  have he :
      hNum (tensorPow gamma6 1) = hNum gamma6 :=
    hNum_eq_of_equiv unwrap unwrap (fun x y => by
      constructor
      · intro h
        exact h 0
      · intro h i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact h)
  rw [hN, he, ← C_card]
  exact le_hNum C_good

theorem at_zero : 1 ≤ hN gamma6 0 := by
  have h : NoEmptyRow gamma6 := by
    unfold NoEmptyRow
    decide
  exact one_le_hN gamma6 h 0

theorem gamma6_exact (N : ℕ) : hN gamma6 N = 6^N := by
  apply le_antisymm (gamma6_upper N)
  induction N with
  | zero => simpa only [pow_zero] using at_zero
  | succ n ih =>
      have hp : 6^n * 6 ≤ hN gamma6 n * hN gamma6 1 := Nat.mul_le_mul ih at_one
      rw [pow_succ]
      exact hp.trans (hN_mul_le_add gamma6 n 1)

#print axioms gamma6_exact
end HellyCubelikeSix
