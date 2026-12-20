module
public import HellyGraphBalls
public import HellyGraphCharacteristic
@[expose] public section


namespace HellyRookShrikhandeApplication
open HellyCapacity
open HellyGraphBalls
open HellyGraphCharacteristic
open HellyShrikhandeRook

noncomputable def closedBallAt (g : Bool) (N : ℕ) (y : Word N) : Set (Word N) :=
  letI := HellyRookShrikhandeMetric.wordMetric g N
  Metric.closedBall y (2 * (N : ℝ) - 1/2)

theorem closedBallAt_eq_ballAt (g : Bool) (N : ℕ) :
    closedBallAt g N = ballAt g N := by
  funext y
  ext x
  change ((HellyRookShrikhandeMetric.wordNatDistance g N x y : ℕ) : ℝ) ≤
    2 * (N : ℝ) - 1/2 ↔ ((HellyRookShrikhandeMetric.wordNatDistance g N x y : ℕ) : ℝ) <
    2 * (N : ℝ) - 1/2
  constructor
  · intro h
    apply lt_of_le_of_ne h
    intro he
    let a := HellyRookShrikhandeMetric.wordNatDistance g N x y
    have he' : (2 * a + 1 : ℕ) = 4 * N := by
      exact_mod_cast (show (2 : ℝ) * a + 1 = 4 * (N : ℝ) by
        change (a : ℝ) = 2 * (N : ℝ) - 1/2 at he
        linarith)
    omega
  · exact le_of_lt

noncomputable def closedBallNumber (g : Bool) (N : ℕ) : ℕ :=
  letI := (Set.finite_range (closedBallAt g N)).fintype
  hNum (fun (x : Word N) (b : Set.range (closedBallAt g N)) => x ∉ b.val)

theorem closedBallNumber_eq (g : Bool) (N : ℕ) :
    closedBallNumber g N = ballNumber g N := by
  let f := fun (B : Word N → Set (Word N)) =>
    letI := (Set.finite_range B).fintype
    hNum (fun (x : Word N) (b : Set.range B) => x ∉ b.val)
  exact congrArg f (closedBallAt_eq_ballAt g N)

/-- Exact asymptotic separation for the strict near-diameter metric balls
of the rook and Shrikhande direct products, despite adjacency and
combinatorial Laplacian characteristic-polynomial equality. -/
theorem cospectral_separation :
    (adj rookMove).charpoly = (adj shrMove).charpoly ∧
    (laplacian rookMove).charpoly = (laplacian shrMove).charpoly ∧
    Filter.Tendsto (root (closedBallNumber false)) Filter.atTop (nhds 4) ∧
    Filter.Tendsto (root (closedBallNumber true)) Filter.atTop (nhds 6) := by
  refine ⟨adjacency_charpoly_eq.symm, laplacian_charpoly_eq.symm, ?_, ?_⟩
  · simpa only [show closedBallNumber false = ballNumber false from funext (closedBallNumber_eq false), rook_ball_capacity] using ball_roots_converge false
  · simpa only [show closedBallNumber true = ballNumber true from funext (closedBallNumber_eq true), shrikhande_ball_capacity] using ball_roots_converge true

#print axioms HellyRookShrikhandeApplication.closedBallNumber_eq
#print axioms HellyRookShrikhandeApplication.cospectral_separation
end HellyRookShrikhandeApplication
