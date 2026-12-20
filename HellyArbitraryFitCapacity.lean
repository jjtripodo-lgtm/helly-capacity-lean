module
public import HellyArbitraryFitRankUpper
public import HellyCapacity.Theorem1
@[expose] public section


namespace HellyArbitraryFit
open HellyCapacity

/-- The general fitting-rank upper bound on the actual covering capacity,
over any field; the fit must have exactly the support of the relation. -/
theorem CH_le_fitting_rank {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {K : X → Y → Prop} {B : Matrix X Y F} (hB : Fits K B) :
    CH K ≤ (B.rank : ℝ) := by
  unfold CH capacity
  apply ciSup_le
  intro n
  unfold root
  have hn : (hN K (n+1) : ℝ) ≤ (B.rank : ℝ)^(n+1) := by
    exact_mod_cast hN_le_rank_pow hB (n+1)
  calc
    _ ≤ ((B.rank : ℝ)^(n+1)) ^ (((n+1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
    _ = (B.rank : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.succ_ne_zero n)

/-- When a clutter-reduced relation has a triangular template equal in
size to the fitting rank, the capacity is exactly that common value. -/
theorem CH_eq_template_rank {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    [Nonempty X] {K : X → Y → Prop} (h0 : NoEmptyRow K) (hC : ClutterReduced K)
    {B : Matrix X Y F} (hB : Fits K B) {k : ℕ} (hr : B.rank = k)
    {x : Fin k → X} {y : Fin k → Y} (hT : IsLowerTriangular K x y) :
    CH K = (k : ℝ) := by
  exact le_antisymm (by simpa only [hr] using CH_le_fitting_rank hB)
    (natCast_le_CH_of_template h0 hC hT)

#print axioms CH_le_fitting_rank
#print axioms CH_eq_template_rank
end HellyArbitraryFit
