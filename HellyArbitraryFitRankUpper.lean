module
public import HellyArbitraryFitRankLower
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
@[expose] public section



namespace HellyArbitraryFit
open scoped BigOperators
open Matrix

theorem exists_rank_factor {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    (B : Matrix X Y F) :
    ∃ L : Matrix X (Fin B.rank) F, ∃ U : Matrix (Fin B.rank) Y F, L * U = B := by
  classical
  rw [Matrix.rank_eq_finrank_span_cols]
  let W := Submodule.span F (Set.range B.col)
  let : Module.Finite F W := Module.Finite.span_of_finite F (Set.finite_range B.col)
  let bas := Module.finBasis F W
  let w (y : Y) : W := ⟨B.col y,Submodule.subset_span ⟨y,rfl⟩⟩
  let L : Matrix X (Fin (Module.finrank F W)) F := fun x i => (bas i).val x
  let U : Matrix (Fin (Module.finrank F W)) Y F := fun i y => bas.repr (w y) i
  refine ⟨L,U,?_⟩
  ext x y
  rw [Matrix.mul_apply]
  have e := congrArg (fun f : W => f.val x) (bas.sum_repr (w y))
  simpa only [Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
    Pi.smul_apply, smul_eq_mul, L,U,w, Matrix.col, Matrix.transpose_apply, mul_comm] using e

/-- The concrete tensor fitting matrix; the entry is exactly the product
of the base entries, not a chosen rank witness. -/
def tensorFit {X Y F : Type*} [CommMonoid F] (B : Matrix X Y F) (N : ℕ) :
    Matrix (Fin N → X) (Fin N → Y) F :=
  fun x y => ∏ i, B (x i) (y i)

theorem tensorFit_fits {X Y F : Type*} [Field F] {K : X → Y → Prop}
    {B : Matrix X Y F} (hB : Fits K B) (N : ℕ) :
    Fits (HellyCapacity.tensorPow K N) (tensorFit B N) := by
  intro x y
  change (∏ i, B (x i) (y i)) ≠ 0 ↔ ∀ i, K (x i) (y i)
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun i => hB (x i) (y i)

theorem tensorFit_mul {X J Y F : Type*} [Fintype J] [Field F]
    (L : Matrix X J F) (U : Matrix J Y F) (N : ℕ) :
    tensorFit (L * U) N = tensorFit L N * tensorFit U N := by
  classical
  ext x y
  change (∏ i, (L*U) (x i) (y i)) =
    ∑ u : Fin N → J, (∏ i, L (x i) (u i)) * (∏ i, U (u i) (y i))
  simp only [Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem tensorFit_rank_le_pow {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    (B : Matrix X Y F) (N : ℕ) : (tensorFit B N).rank ≤ B.rank^N := by
  classical
  obtain ⟨L,U,hLU⟩ := exists_rank_factor B
  calc
    _ = (tensorFit L N * tensorFit U N).rank := by rw [← tensorFit_mul,hLU]
    _ ≤ (tensorFit U N).rank := Matrix.rank_mul_le_right _ _
    _ ≤ Fintype.card (Fin N → Fin B.rank) := Matrix.rank_le_card_height (tensorFit U N)
    _ = _ := by simp

theorem hN_le_rank_pow {X Y F : Type*} [Fintype X] [Fintype Y] [Field F]
    {K : X → Y → Prop} {B : Matrix X Y F} (hB : Fits K B) (N : ℕ) :
    HellyCapacity.hN K N ≤ B.rank^N := by
  calc
    _ ≤ HellyCapacity.mN K N := HellyCapacity.hN_le_mN K N
    _ ≤ HellyCapacity.tN K N := HellyCapacity.mN_le_tN K N
    _ ≤ (tensorFit B N).rank := tN_le_rank_of_power_fit K N (tensorFit_fits hB N)
    _ ≤ _ := tensorFit_rank_le_pow B N

/-- Exact minimum over the choice of field, expressed without quantifying
over a universe of all fields as a set: this field attains it; any rival
fitting matrix over any field has at least this rank. -/
theorem exact_fit_minimum_of_template {X Y F E : Type*} [Fintype X] [Fintype Y]
    [Field F] [Field E] {K : X → Y → Prop} {B : Matrix X Y F}
    (hB : Fits K B) {k : ℕ} (hRank : B.rank = k)
    {r : Fin k → X} {c : Fin k → Y}
    (hT : HellyCapacity.IsLowerTriangular K r c) (N : ℕ)
    {A : Matrix (Fin N → X) (Fin N → Y) E} (hA : Fits (HellyCapacity.tensorPow K N) A) :
    (tensorFit B N).rank = k^N ∧ k^N ≤ A.rank := by
  have hk0 : k ≤ HellyCapacity.tN K 1 := by
    exact HellyCapacity.le_tNum_of_triangular (R := HellyCapacity.tensorPow K 1)
      (r := fun i _ => r i) (c := fun i _ => c i)
      ⟨fun i _ => hT.1 i,fun i j h => hT.2 i j (h 0)⟩
  have hEvery : ∀ n : ℕ, k^n ≤ HellyCapacity.tN K n := by
    intro n
    induction n with
    | zero =>
      have h : HellyCapacity.IsLowerTriangular (HellyCapacity.tensorPow K 0)
          (fun (_ : Fin 1) t => Fin.elim0 t : Fin 1 → Fin 0 → X)
          (fun (_ : Fin 1) t => Fin.elim0 t : Fin 1 → Fin 0 → Y) :=
        ⟨fun _ t => Fin.elim0 t,fun i j _ => (Subsingleton.elim j i).le⟩
      simpa only [pow_zero, HellyCapacity.tN] using HellyCapacity.le_tNum_of_triangular h
    | succ n hn =>
      rw [pow_succ]
      exact (Nat.mul_le_mul hn hk0).trans (HellyCapacity.tN_mul_le_add K n 1)
  have hkN := hEvery N
  refine ⟨le_antisymm (?_) (hkN.trans (tN_le_rank_of_power_fit K N (tensorFit_fits hB N))),
    hkN.trans (tN_le_rank_of_power_fit K N hA)⟩
  simpa only [hRank] using tensorFit_rank_le_pow B N

#print axioms HellyArbitraryFit.exists_rank_factor
#print axioms HellyArbitraryFit.tensorFit_rank_le_pow
#print axioms HellyArbitraryFit.hN_le_rank_pow
#print axioms HellyArbitraryFit.exact_fit_minimum_of_template
end HellyArbitraryFit
