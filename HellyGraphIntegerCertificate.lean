module
public import HellyGraphSpectrumFinite
@[expose] public section


namespace HellyGraphIntegerCertificate
open HellyShrikhandeRook HellyGraphSpectrumFinite
open scoped BigOperators

def pData : Array (Array Int) := #[
  #[9,1,1,1,9,1,1,1,5,-3,-3,-3,-7,1,1,1],
  #[-1,-1,-5,-1,5,1,5,5,-1,11,3,-5,1,1,1,-3],
  #[-1,3,7,3,3,7,-5,7,-5,-1,3,-1,-5,-1,3,-1],
  #[-3,-7,1,9,3,3,3,-1,5,5,1,5,-1,-5,-1,-1],
  #[9,5,1,1,3,-1,-1,-1,-7,1,1,5,7,-1,-5,-1],
  #[-1,3,-5,-1,-1,7,3,-5,3,-1,7,3,-1,7,-5,3],
  #[3,3,3,-1,-3,5,9,-3,-5,-1,-5,3,1,-3,5,5],
  #[1,1,-3,-3,-3,1,1,5,5,-3,9,1,5,-7,1,5],
  #[7,-1,-1,7,-5,3,-5,3,3,3,-5,-5,3,3,3,3],
  #[-3,5,1,-3,3,-1,-5,-5,5,9,1,1,-1,-1,7,3],
  #[1,-3,9,5,1,-3,1,-3,-3,1,5,-7,1,5,1,5],
  #[-1,-5,-5,3,5,-3,-3,1,-1,-1,3,7,1,5,9,1],
  #[-5,7,3,3,5,1,1,1,3,-5,-5,-1,9,1,-3,1],
  #[1,-3,5,-7,-3,5,1,1,5,1,1,5,5,5,1,-7],
  #[1,9,1,5,-5,-5,7,3,1,-3,1,1,-1,3,3,-5],
  #[-1,-1,3,-5,-1,-5,3,7,3,3,-1,7,-1,3,-5,7]
]

def qData : Array (Array Int) := #[
  #[9,-1,-3,-1,9,-1,1,3,5,-1,1,-1,-7,3,1,-1],
  #[0,0,4,-4,4,4,0,0,0,8,-4,-4,4,-4,8,0],
  #[1,-5,5,3,1,-5,1,-1,-3,3,9,-5,1,7,1,3],
  #[-2,-2,2,10,2,2,-2,-2,6,-2,2,2,2,-6,6,-2],
  #[9,5,1,1,3,-1,-1,-1,-7,1,1,5,7,-1,-5,-1],
  #[0,2,8,2,-2,8,6,0,4,-2,-4,-2,2,4,-6,-4],
  #[3,7,-5,3,-3,1,9,1,-5,-5,3,-1,1,1,5,1],
  #[0,6,8,-2,-2,-4,-2,4,4,-6,-4,2,2,0,2,8],
  #[7,-3,-5,5,-5,1,-5,5,3,5,-1,-3,3,5,3,1],
  #[-4,8,0,4,4,0,0,-4,4,8,0,-4,-4,0,0,4],
  #[-1,1,3,1,3,5,-5,9,-5,1,7,1,-5,1,3,-3],
  #[-2,-6,2,6,6,2,2,-2,-2,2,-6,6,-2,2,2,6],
  #[-5,3,-5,-1,5,-3,1,5,3,-1,3,3,9,5,-3,-3],
  #[0,2,0,-6,-2,8,-2,-8,4,-2,4,6,2,4,2,4],
  #[1,1,1,-3,-5,-5,7,3,1,5,1,9,-1,3,3,-5],
  #[0,-2,0,-2,-2,4,6,4,4,2,4,2,2,-8,-6,8]
]

def pInt (i j : Vertex) : ℤ := (pData.getD i.val #[]).getD j.val 0
def qInt (i j : Vertex) : ℤ := (qData.getD i.val #[]).getD j.val 0

/- The certificate calculations below use only small integers. The three
   divisions are introduced algebraically, after the finite checks. -/
set_option maxRecDepth 80000 in
set_option maxHeartbeats 1000000 in
theorem verifyBoth : ∀ i j : Vertex,
    (∑ k : Vertex, pInt i k * qInt k j) = (if i = j then 256 else 0 : ℤ) ∧
    (∑ k : Vertex, qInt i k * pInt k j) = (if i = j then 256 else 0 : ℤ) ∧
    (∑ k : Vertex, (entry rookMove i k : ℤ) * pInt k j) =
      (∑ k : Vertex, pInt i k * (entry shrMove k j : ℤ)) := by decide


#print axioms verifyBoth
end HellyGraphIntegerCertificate
