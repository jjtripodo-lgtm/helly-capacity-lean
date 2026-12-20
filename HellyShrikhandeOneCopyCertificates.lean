module
public import HellyShrikhandeRookFinite
@[expose] public section


namespace HellyShrikhandeRook

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def isPrivate (W : List Nat) : Bool :=
  W.all fun y => V.any fun x => shrFar x y && W.all (fun z => y == z || !(shrFar x z))

def covers (W : List Nat) : Bool := V.all fun x => W.any (shrFar x)

def combinations : Nat → List Nat → List (List Nat)
  | 0, _ => [[]]
  | _+1, [] => []
  | k+1, x::xs => (combinations k xs).map (fun ys => x::ys) ++ combinations (k+1) xs

theorem base_cover_four : isPrivate [0,1,2,3] = true ∧ covers [0,1,2,3] = true := by decide

/-- Through-zero would be enough for an upper bound since the relation
is translation invariant and private families are hereditary. This
checks literally all choose(15,4) ordered representatives. -/
theorem no_private_five_through_zero :
    (combinations 4 (V.drop 1)).all (fun ys => !(isPrivate (0::ys))) = true := by decide

end HellyShrikhandeRook
#print axioms HellyShrikhandeRook.base_cover_four
#print axioms HellyShrikhandeRook.no_private_five_through_zero
