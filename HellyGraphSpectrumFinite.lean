module
public import HellyShrikhandeRookFinite
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section



namespace HellyGraphSpectrumFinite
open HellyShrikhandeRook
open scoped BigOperators

abbrev Vertex := Fin 16

def adjacency (move : Nat → Bool) (x y : Vertex) : Bool := move (delta x.val y.val)

def entry (move : Nat → Bool) (x y : Vertex) : Nat :=
  if adjacency move x y then 1 else 0

def primitive (move : Nat → Bool) : Prop :=
  (∀ x : Vertex, entry move x x = 0) ∧
  (∀ x y : Vertex, entry move x y = entry move y x) ∧
  (∀ x : Vertex, (∑ y : Vertex, entry move x y) = 6) ∧
  (∀ x y : Vertex, (∑ z : Vertex, entry move x z * entry move z y) =
    if x = y then 6 else 2)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem shr_graph_primitive : primitive shrMove := by
  unfold primitive
  decide

theorem rook_graph_primitive : primitive rookMove := by
  unfold primitive
  decide

theorem both_same_far_dictionary :
    (∀ x y : Vertex, shrFar x.val y.val =
      (decide (x ≠ y) && !adjacency shrMove x y)) ∧
    (∀ x y : Vertex, rookFar x.val y.val =
      (decide (x ≠ y) && !adjacency rookMove x y)) := by decide

#print axioms shr_graph_primitive
#print axioms rook_graph_primitive
#print axioms both_same_far_dictionary
end HellyGraphSpectrumFinite
