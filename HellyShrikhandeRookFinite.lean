module
public import Std
@[expose] public section


/- SOURCE_ONLY. Finite primitive certificates, not a formalization of
Hall's theorem, asymptotic capacity or metric-ball equivalence.
No native_decide, custom axioms, sorry, or admit. -/
namespace HellyShrikhandeRook
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def V : List Nat := List.range 16
def L : List Nat := List.range 6
def U : List Nat := List.range 64
def F : List Nat := List.range 4

def shrMove (x : Nat) : Bool := x == 1 || x == 3 || x == 4 || x == 5 || x == 12 || x == 15

def rookMove (x : Nat) : Bool := (x/4 == 0) != (x%4 == 0)

def delta (x y : Nat) : Nat :=
  4*((4+y/4-x/4)%4)+((4+y%4-x%4)%4)

def shrFar (x y : Nat) : Bool := delta x y != 0 && !(shrMove (delta x y))

def rookFar (x y : Nat) : Bool := x/4 != y/4 && x%4 != y%4

def cardinal (xs : List Nat) (p : Nat → Bool) : Nat := (xs.filter p).length

def srgCheck (move : Nat → Bool) : Bool :=
  V.all fun x => !(move (delta x x)) &&
    (cardinal V (fun y => move (delta x y)) == 6) &&
    V.all fun y => x == y ||
      cardinal V (fun z => move (delta x z) && move (delta y z)) == 2

theorem exact_srg_tables : srgCheck shrMove = true ∧ srgCheck rookMove = true := by decide

/-- GF(4) with 2=ω, 3=ω+1 and ω²=ω+1. The values label
constant/linear coefficients over GF(2); adding is xor. -/
def plus (x y : Nat) : Nat := Nat.xor x y
def times (x y : Nat) : Nat :=
  ((#[#[0,0,0,0],#[0,1,2,3],#[0,2,3,1],#[0,3,1,2]] : Array (Array Nat)).getD x #[]).getD y 0

def fieldTable : Bool :=
  F.all fun x => (plus x 0 == x) && (plus x x == 0) && (times x 1 == x) &&
    (times x 0 == 0) && (x == 0 || times (times x x) x == 1) &&
    F.all fun y => decide (plus x y < 4) && decide (times x y < 4) &&
      (plus x y == plus y x) && (times x y == times y x) &&
      F.all fun z => (plus (plus x y) z == plus x (plus y z)) &&
        (times (times x y) z == times x (times y z)) &&
        (times x (plus y z) == plus (times x y) (times x z))

theorem gf4_table_valid : fieldTable = true := by decide

def weight : Array Nat := #[0,0,1,0,0,0,2,3,2,1,3,1,0,3,2,0]
def schrFit (x y : Nat) : Nat := weight.getD (delta x y) 0

def basis : Array (Array Nat) := #[
  #[1,0,0,0,0,0,2,3,3,1,2,1,0,3,2,0],
  #[0,1,0,0,0,0,3,2,1,3,1,2,3,0,0,2],
  #[0,0,1,0,0,0,2,3,2,1,3,1,0,3,2,0],
  #[0,0,0,1,0,0,3,2,1,2,1,3,3,0,0,2],
  #[0,0,0,0,1,0,1,0,0,0,0,0,1,0,1,0],
  #[0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,1]]

def fitViaSix (x y : Nat) : Nat :=
  L.foldl (fun c j => plus c (times (schrFit x j) ((basis.getD j #[]).getD y 0))) 0

def rookFit (x y : Nat) : Nat := times (plus (x/4) (y/4)) (plus (x%4) (y%4))

def validFits : Bool :=
  V.all fun x => V.all fun y =>
    ((schrFit x y != 0) == shrFar x y) &&
    (schrFit x y == fitViaSix x y) &&
    ((rookFit x y != 0) == rookFar x y)

theorem recorded_fits_and_factorization : validFits = true := by decide

/-- Consequently six fitted generator rows suffice on the high side.
The strict lower triangular support below supplies the rank lower by
the ordinary determinant argument; neither statement uses a search. -/
def receiver : Array Nat := #[0,1,5,4,3,2]
def center : Array Nat := #[2,3,12,1,5,0]

def triangular : Bool :=
  L.all fun i => L.all fun j =>
    if i ≤ j then shrFar (receiver.getD i 0) (center.getD j 0) == (i == j) else true

theorem lower_triangle_support : triangular = true := by decide

end HellyShrikhandeRook
#print axioms HellyShrikhandeRook.exact_srg_tables
#print axioms HellyShrikhandeRook.gf4_table_valid
#print axioms HellyShrikhandeRook.recorded_fits_and_factorization
#print axioms HellyShrikhandeRook.lower_triangle_support
