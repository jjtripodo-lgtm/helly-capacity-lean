module
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section



namespace HellyArbitraryFit

def Fits {X Y F : Type*} [Zero F] (K : X → Y → Prop) (B : Matrix X Y F) : Prop :=
  ∀ x y, B x y ≠ 0 ↔ K x y

theorem sampled_triangle_det_ne_zero {X Y F : Type*} [CommRing F] [IsDomain F]
    {K : X → Y → Prop} {B : Matrix X Y F} (hB : Fits K B) {k : ℕ}
    {r : Fin k → X} {c : Fin k → Y}
    (hdiag : ∀ i, K (r i) (c i))
    (htri : ∀ i j, K (r i) (c j) → j ≤ i) :
    (B.submatrix r c).det ≠ 0 := by
  let A := B.submatrix r c
  have hlow : A.IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    change B (r i) (c j) = 0
    by_contra! hn
    exact (not_le_of_gt hij) (htri i j ((hB _ _).1 hn))
  apply hlow.det_ne_zero_iff.mpr
  intro i
  exact (hB _ _).2 (hdiag i)

#print axioms HellyArbitraryFit.sampled_triangle_det_ne_zero
end HellyArbitraryFit
