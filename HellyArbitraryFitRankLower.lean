module
public import HellyArbitraryFitDet
public import HellyCapacity.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section



namespace HellyArbitraryFit

theorem template_le_rank {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {K : X → Y → Prop} {B : Matrix X Y F} (hB : Fits K B) {k : ℕ}
    {r : Fin k → X} {c : Fin k → Y}
    (hT : HellyCapacity.IsLowerTriangular K r c) : k ≤ B.rank := by
  classical
  have hdet := sampled_triangle_det_ne_zero hB hT.1 hT.2
  have hsample : (B.submatrix r c).rank = k := by
    simpa only [Fintype.card_fin] using Matrix.rank_of_det_ne_zero hdet
  rw [← hsample]
  exact Matrix.rank_submatrix_le B r c

theorem tNum_le_rank {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {K : X → Y → Prop} {B : Matrix X Y F} (hB : Fits K B) :
    HellyCapacity.tNum K ≤ B.rank := by
  obtain ⟨r,c,hT⟩ := HellyCapacity.exists_triangular_tNum (R := K)
  exact template_le_rank hB hT

theorem tN_le_rank_of_power_fit {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    (K : X → Y → Prop) (N : ℕ) {B : Matrix (Fin N → X) (Fin N → Y) F}
    (hB : Fits (HellyCapacity.tensorPow K N) B) :
    HellyCapacity.tN K N ≤ B.rank :=
  tNum_le_rank hB

#print axioms HellyArbitraryFit.template_le_rank
#print axioms HellyArbitraryFit.tNum_le_rank
#print axioms HellyArbitraryFit.tN_le_rank_of_power_fit
end HellyArbitraryFit
