module
public import HellyCanonicalFiniteBridge
public import HellyF4Minimal
@[expose] public section



namespace HellyCubelikeFits
open HellyCapacity HellyCoverUpperFit HellyF4Minimal
open scoped BigOperators
abbrev Vertex := Fin 32

instance : Fintype K where
  elems := {.z,.o,.two,.three}
  complete w := by cases w <;> simp

def digit (weights : Array Nat) (x y : Vertex) : Nat :=
  weights.getD (Nat.xor x.val y.val) 0
def leftDigit {n : ℕ} (weights pivots : Array Nat) (x : Vertex) (i : Fin n) : Nat :=
  weights.getD (Nat.xor x.val (pivots.getD i.val 0)) 0
def rightDigit {n : ℕ} (coeff : Array (Array Nat)) (i : Fin n) (y : Vertex) : Nat :=
  (coeff.getD i.val #[]).getD y.val 0

def checkedFit {n : ℕ} (weights pivots : Array Nat) (coeff : Array (Array Nat))
    (R : Vertex → Vertex → Prop) (h : ∀ x y : Vertex,
      ((∑ i : Fin n, decode (leftDigit weights pivots x i) *
        decode (rightDigit coeff i y)) ≠ 0) ↔ R x y) : FitsWidth K R n where
  L x i := decode (leftDigit weights pivots x i)
  V i y := decode (rightDigit coeff i y)
  support := h

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def table6 : Array Nat := #[0,1,1,0,1,1,0,0,1,0,0,1,1,1,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,0,0]
def pivots6 : Array Nat := #[0,1,2,4,5,16]
def coeff6 : Array (Array Nat) := #[
  #[1,0,0,1,0,0,1,1,0,1,1,0,0,0,1,1,0,1,0,1,1,1,1,1,1,0,1,0,1,1,1,1],
  #[0,1,0,1,0,0,0,0,1,0,1,0,0,0,0,0,0,1,1,0,0,0,1,1,1,0,0,1,0,0,1,1],
  #[0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1,0,0,1,1],
  #[0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,1,0,0,1,1,1,0,0,1,0,0,1,1,0,1,1,0],
  #[0,0,0,0,0,1,0,1,0,0,0,0,1,0,1,0,0,0,1,1,0,1,1,0,0,0,1,1,1,0,0,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
]
def gamma6 : Vertex → Vertex → Prop := fun x y => digit table6 x y ≠ 0
instance : DecidableRel gamma6 := fun x y => inferInstanceAs (Decidable (digit table6 x y ≠ 0))
theorem gamma6_fit_check :
    ∀ x y : Vertex, ((∑ i : Fin 6, decode (leftDigit table6 pivots6 x i) *
      decode (rightDigit coeff6 i y)) ≠ 0) ↔ gamma6 x y := by decide
def gamma6Fit : FitsWidth K gamma6 6 :=
  checkedFit table6 pivots6 coeff6 gamma6 gamma6_fit_check
theorem gamma6_upper (N : ℕ) : hN gamma6 N ≤ 6^N := by
  unfold hN
  rw [← HellyCanonicalFiniteBridge.upper_eq_hNum]
  exact upperCoverNumber_tensor_bound gamma6Fit N

def table10 : Array Nat := #[0,2,0,0,1,0,0,0,0,0,0,0,2,0,0,1,1,2,1,2,0,0,1,2,2,0,0,0,0,0,0,1]
def pivots10 : Array Nat := #[0,1,2,3,4,5,6,7,8,16]
def coeff10 : Array (Array Nat) := #[
  #[1,0,0,0,0,0,0,0,0,1,1,2,1,3,0,1,0,3,3,2,1,3,3,2,3,1,3,0,2,3,2,3],
  #[0,1,0,0,0,0,0,0,0,1,3,0,2,0,0,1,0,3,1,0,0,2,1,0,3,1,2,1,1,0,1,0],
  #[0,0,1,0,0,0,0,0,0,3,1,0,1,0,0,2,0,1,3,0,0,1,2,0,1,2,1,3,0,1,0,1],
  #[0,0,0,1,0,0,0,0,0,3,3,2,3,2,1,3,0,1,1,2,0,1,1,3,0,3,1,3,3,2,3,2],
  #[0,0,0,0,1,0,0,0,0,2,1,0,1,0,0,3,0,2,2,3,1,2,2,3,2,3,2,3,3,1,3,0],
  #[0,0,0,0,0,1,0,0,0,2,2,3,2,3,1,2,0,2,1,0,0,3,1,0,3,2,3,2,1,3,0,3],
  #[0,0,0,0,0,0,1,0,0,1,1,3,1,2,0,1,0,1,2,0,0,1,3,0,1,0,1,0,0,3,0,2],
  #[0,0,0,0,0,0,0,1,0,1,2,0,3,0,0,1,0,1,1,3,0,1,1,2,0,1,0,1,3,0,2,0],
  #[0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1],
  #[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]
]
def gamma10 : Vertex → Vertex → Prop := fun x y => digit table10 x y ≠ 0
instance : DecidableRel gamma10 := fun x y => inferInstanceAs (Decidable (digit table10 x y ≠ 0))
theorem gamma10_fit_check :
    ∀ x y : Vertex, ((∑ i : Fin 10, decode (leftDigit table10 pivots10 x i) *
      decode (rightDigit coeff10 i y)) ≠ 0) ↔ gamma10 x y := by decide
def gamma10Fit : FitsWidth K gamma10 10 :=
  checkedFit table10 pivots10 coeff10 gamma10 gamma10_fit_check
theorem gamma10_upper (N : ℕ) : hN gamma10 N ≤ 10^N := by
  unfold hN
  rw [← HellyCanonicalFiniteBridge.upper_eq_hNum]
  exact upperCoverNumber_tensor_bound gamma10Fit N

#print axioms gamma6_fit_check
#print axioms gamma10_fit_check
#print axioms gamma6_upper
#print axioms gamma10_upper
end HellyCubelikeFits
