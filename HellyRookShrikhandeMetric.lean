module
public import HellyShrikhandeRookFinite
public import HellyMetricDictionary
public import Mathlib.Topology.MetricSpace.Defs
@[expose] public section



namespace HellyRookShrikhandeMetric
open HellyShrikhandeRook
open scoped BigOperators

abbrev Vertex := Fin 16

def far (shr : Bool) (x y : Vertex) : Bool :=
  if shr then shrFar x.val y.val else rookFar x.val y.val

def adj (shr : Bool) (x y : Vertex) : Bool :=
  if shr then shrMove (delta x.val y.val) else rookMove (delta x.val y.val)

def distance (shr : Bool) (x y : Vertex) : ℕ :=
  if x = y then 0 else if far shr x y then 2 else 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_dictionary :
    (∀ g x y, far g x y = far g y x) ∧
    (∀ g x y, distance g x y = 2 ↔ far g x y = true) ∧
    (∀ g x y, distance g x y = 1 ↔ adj g x y = true) ∧
    (∀ g x y, far g x y = true →
       ∃ z : Vertex, adj g x z = true ∧ adj g z y = true) := by decide

theorem rook_diameter_witness : distance false 0 5 = 2 := by decide
theorem shr_diameter_witness : distance true 0 2 = 2 := by decide

theorem distance_self (g : Bool) (x : Vertex) : distance g x x = 0 := by
  simp [distance]

theorem distance_le_two (g : Bool) (x y : Vertex) : distance g x y ≤ 2 := by
  unfold distance
  split
  · decide
  · split <;> decide

theorem distance_pos (g : Bool) {x y : Vertex} (h : x ≠ y) :
    0 < distance g x y := by
  simp only [distance, h, ite_false]
  split <;> decide

theorem distance_comm (g : Bool) (x y : Vertex) :
    distance g x y = distance g y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp only [distance, h, Ne.symm h, ite_false, finite_dictionary.1 g x y]

theorem distance_triangle (g : Bool) (x y z : Vertex) :
    distance g x z ≤ distance g x y + distance g y z := by
  by_cases hxy : x = y
  · subst y; rw [distance_self,zero_add]
  by_cases hyz : y = z
  · subst z; rw [distance_self,add_zero]
  have h₁ := distance_pos g hxy
  have h₂ := distance_pos g hyz
  have h₃ := distance_le_two g x z
  omega

/-- These are literal unweighted shortest-path distances: d=0 only on the
diagonal, d=1 iff there is an edge, every remaining pair has a two-edge path,
and each of the two graphs has a pair at distance two. The product metric
below is a sum, so its radius is 2N−1/2, not 3/2. -/
def wordNatDistance (g : Bool) (N : ℕ) (x y : Fin N → Vertex) : ℕ :=
  ∑ i, distance g (x i) (y i)

@[instance_reducible]
def wordMetric (g : Bool) (N : ℕ) : MetricSpace (Fin N → Vertex) where
  dist x y := wordNatDistance g N x y
  dist_self x := by simp [wordNatDistance,distance_self]
  dist_comm x y := by simp only [wordNatDistance,distance_comm g] 
  dist_triangle x y z := by
    have h : wordNatDistance g N x z ≤
        wordNatDistance g N x y + wordNatDistance g N y z := by
      unfold wordNatDistance
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum (fun i _ => distance_triangle g (x i) (y i) (z i))
    exact_mod_cast h
  eq_of_dist_eq_zero := by
    intro x y h
    funext i
    by_contra hi
    have hs : 0 < wordNatDistance g N x y :=
      (distance_pos g hi).trans_le (Finset.single_le_sum
        (fun j _ => Nat.zero_le (distance g (x j) (y j))) (Finset.mem_univ i))
    have hz : wordNatDistance g N x y = 0 := by exact_mod_cast h
    omega

/-- On this exact metric carrier, the far-word relation is the complement
of the open ball, with a strict half-integer gap and no boundary points. -/
theorem ball_complement_iff_product_far (g : Bool) (N : ℕ) (x y : Fin N → Vertex) :
    letI := wordMetric g N
    x ∉ Metric.ball y (2*(N:ℝ) - 1/2) ↔ ∀ i, far g (x i) (y i) = true := by
  let := wordMetric g N
  change ¬ ((wordNatDistance g N x y : ℕ) : ℝ) < 2*(N:ℝ)-1/2 ↔ _
  have hh := HellyMetricDictionary.sum_gt_max_sub_half_iff
    (fun i : Fin N => distance g (x i) (y i)) 2
    (fun i => distance_le_two g (x i) (y i))
  have hstrict : ¬ ((wordNatDistance g N x y : ℕ) : ℝ) < 2*(N:ℝ)-1/2 ↔
      2*(N:ℝ)-1/2 < ((wordNatDistance g N x y : ℕ) : ℝ) := by
    rw [not_lt]
    have hne : ((wordNatDistance g N x y : ℕ) : ℝ) ≠ 2*(N:ℝ)-1/2 := by
      intro he
      have he' : (2*wordNatDistance g N x y + 1 : ℕ) = 4*N := by
        exact_mod_cast (show (2:ℝ)*wordNatDistance g N x y + 1 = 4*(N:ℝ) by linarith)
      omega
    exact ⟨fun h => lt_of_le_of_ne h (Ne.symm hne),le_of_lt⟩
  rw [hstrict]
  have hh' : 2*(N:ℝ)-1/2 < ((wordNatDistance g N x y : ℕ) : ℝ) ↔
      ∀ i, distance g (x i) (y i) = 2 := by
    simpa only [wordNatDistance,Nat.cast_sum,Nat.cast_ofNat,Fintype.card_fin,mul_comm] using hh
  rw [hh']
  exact forall_congr' fun i => finite_dictionary.2.1 g (x i) (y i)

#print axioms HellyRookShrikhandeMetric.finite_dictionary
#print axioms HellyRookShrikhandeMetric.ball_complement_iff_product_far
end HellyRookShrikhandeMetric
