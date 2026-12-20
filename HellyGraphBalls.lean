module
public import HellyRookShrikhandeMetric
public import HellyMetricRealizationQuotient
public import HellyExactGraphCapacity
public import Mathlib.Data.Set.Finite.Basic
@[expose] public section


namespace HellyGraphBalls
open HellyCapacity
open HellyRookShrikhandeMetric
open HellyPaperFiniteLower (rookRel shrRel)

abbrev Word (N : ℕ) := Fin N → Vertex

noncomputable def ballAt (g : Bool) (N : ℕ) (y : Word N) : Set (Word N) :=
  letI := wordMetric g N
  Metric.ball y (2 * (N : ℝ) - 1/2)

noncomputable def ballNumber (g : Bool) (N : ℕ) : ℕ :=
  letI := (Set.finite_range (ballAt g N)).fintype
  hNum (fun (x : Word N) (b : Set.range (ballAt g N)) => x ∉ b.val)

noncomputable def ballCapacity (g : Bool) : ℝ := capacity (ballNumber g)

theorem ballNumber_eq_hN (g : Bool) (N : ℕ) :
    ballNumber g N = hN (fun x y => far g x y = true) N := by
  classical
  let := (Set.finite_range (ballAt g N)).fintype
  unfold ballNumber hN
  rw [← HellyMetricDictionary.hNum_eq_realized_range (ballAt g N)
    (fun x b => x ∉ b)]
  apply congrArg hNum
  funext x y
  exact propext (ball_complement_iff_product_far g N x y)

theorem rook_ball_capacity : ballCapacity false = 4 := by
  unfold ballCapacity
  rw [show ballNumber false = hN rookRel from funext (ballNumber_eq_hN false)]
  exact HellyExactGraphCapacity.rook_capacity

theorem shrikhande_ball_capacity : ballCapacity true = 6 := by
  unfold ballCapacity
  rw [show ballNumber true = hN shrRel from funext (ballNumber_eq_hN true)]
  exact HellyExactGraphCapacity.shrikhande_capacity

theorem ball_roots_converge (g : Bool) :
    Filter.Tendsto (root (ballNumber g)) Filter.atTop (nhds (ballCapacity g)) := by
  have hg : NoEmptyRow (fun x y => far g x y = true) := by
    cases g <;> unfold NoEmptyRow far <;> decide
  let R := fun x y => far g x y = true
  have e : ballNumber g = hN R := funext (ballNumber_eq_hN g)
  unfold ballCapacity
  rw [e]
  exact (supermult_hN hg).tendsto

#print axioms HellyGraphBalls.ball_roots_converge
#print axioms HellyGraphBalls.ballNumber_eq_hN
#print axioms HellyGraphBalls.rook_ball_capacity
#print axioms HellyGraphBalls.shrikhande_ball_capacity
end HellyGraphBalls
