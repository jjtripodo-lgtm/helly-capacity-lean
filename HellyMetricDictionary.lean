module
public import HellyCapacity.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
@[expose] public section



namespace HellyMetricDictionary

theorem nat_le_iff_cast_lt_half (d b : ℕ) :
    d ≤ b ↔ (d : ℝ) < (b : ℝ) + 1/2 := by
  constructor
  · intro h
    have h' : (d : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    by_contra! h'
    have hgap : b + 1 ≤ d := Nat.succ_le_of_lt h'
    have hgap' : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hgap
    linarith

/-- On the designated bounded integer samples, the normalized threshold
has a strict margin. Multiplying by a positive scale and adding any real
offset does not change which pairs pass. -/
theorem bounded_scaled_half (d b M : ℕ) (hd : d ≤ M) (hb : b ≤ M)
    (s o : ℝ) (hs : 0 < s) :
    let u := o + s * (d : ℝ)
    let t := o + s * ((b : ℝ) + 1/2)
    (d ≤ b ↔ u < t) ∧ (d ≤ b → u ≤ t - s/2) ∧
      (b < d → t + s/2 ≤ u) ∧ o ≤ u ∧ u ≤ o + s*(M:ℝ) ∧
      t ≤ o + s*((M:ℝ)+1/2) := by
  dsimp only
  have hdR : (d : ℝ) ≤ M := by exact_mod_cast hd
  have hbR : (b : ℝ) ≤ M := by exact_mod_cast hb
  constructor
  · rw [add_lt_add_iff_left, mul_lt_mul_iff_of_pos_left hs]
    exact nat_le_iff_cast_lt_half d b
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have h' : (d : ℝ) ≤ b := by exact_mod_cast h
    have hg := mul_le_mul_of_nonneg_left h' hs.le
    linarith
  · intro h
    have h' : (b : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    have hg := mul_le_mul_of_nonneg_left h' hs.le
    linarith
  · have hg : 0 ≤ s*(d:ℝ) := mul_nonneg hs.le (Nat.cast_nonneg _)
    linarith
  · have hg := mul_le_mul_of_nonneg_left hdR hs.le
    linarith
  · have hg := mul_le_mul_of_nonneg_left (add_le_add_right hbR (1/2:ℝ)) hs.le
    linarith

/-- Concrete transport, not just equality of maximal numbers: every source
cover column keeps a private witness under the exact coordinate dictionary. -/
theorem minimalCover_transport {A B A' B' : Type*}
    {R : A → B → Prop} {R' : A' → B' → Prop}
    (e : A ≃ A') (f : B ≃ B') (h : ∀ a b, R a b ↔ R' (e a) (f b))
    (D : Finset B) (hD : HellyCapacity.IsMinimalCover R D) :
    HellyCapacity.IsMinimalCover R' (D.map f.toEmbedding) := by
  refine ⟨?_,?_⟩
  · intro a'
    obtain ⟨b,hb,hab⟩ := hD.1 (e.symm a')
    refine ⟨f b,Finset.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    simpa using (h (e.symm a') b).1 hab
  · intro b' hb'
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hb'
    obtain ⟨a,hab,hprivate⟩ := hD.2 b hb
    refine ⟨e a,(h a b).1 hab,?_⟩
    intro c' hc' hac'
    obtain ⟨c,hc,rfl⟩ := Finset.mem_map.mp hc'
    exact congrArg f (hprivate c hc ((h a c).2 hac'))

section ProductMaximum
open scoped BigOperators
variable {I : Type*} [Fintype I]

/-- Strict aggregate threshold at half a lattice unit below the maximum.
This is a sum realization of the AND of the maximum-coordinate tests,
not an AND of separately chosen real thresholds. Includes N=0 and D=0. -/
theorem sum_gt_max_sub_half_iff (d : I → ℕ) (D : ℕ) (hd : ∀ i, d i ≤ D) :
    (Fintype.card I : ℝ) * (D : ℝ) - 1/2 <
      ∑ i, (d i : ℝ) ↔ ∀ i, d i = D := by
  classical
  have hdecomp : (∑ i, d i) + (∑ i, (D - d i)) = Fintype.card I * D := by
    rw [← Finset.sum_add_distrib]
    calc
      (∑ i, (d i + (D-d i))) = ∑ _i : I, D :=
        Finset.sum_congr rfl (fun i _ => Nat.add_sub_of_le (hd i))
      _ = _ := by simp [Nat.mul_comm]
  constructor
  · intro h i
    apply le_antisymm (hd i)
    by_contra! hi
    have hp : 0 < D-d i := Nat.sub_pos_of_lt hi
    have hone : 1 ≤ ∑ j, (D-d j) :=
      (Nat.succ_le_of_lt hp).trans (Finset.single_le_sum (fun j _ => Nat.zero_le (D-d j))
        (Finset.mem_univ i))
    have hgap : (∑ i, d i) + 1 ≤ Fintype.card I * D := by omega
    have hcast : (((∑ i,d i)+1 : ℕ):ℝ) ≤ ((Fintype.card I * D : ℕ):ℝ) := by
      exact_mod_cast hgap
    have hgapR : (∑ i, (d i : ℝ)) + 1 ≤ (Fintype.card I : ℝ)*(D : ℝ) := by
      simpa only [Nat.cast_add,Nat.cast_sum,Nat.cast_one,Nat.cast_mul] using hcast
    linarith
  · intro h
    simp_rw [h]
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith

theorem product_threshold_iff {X Y : Type*}
    (d : I → X → Y → ℕ) (D : ℕ) (hd : ∀ i x y, d i x y ≤ D)
    (x : I → X) (y : I → Y) :
    (Fintype.card I : ℝ)*(D : ℝ)-1/2 < (∑ i, (d i (x i) (y i) : ℝ)) ↔
      ∀ i, d i (x i) (y i) = D :=
  sum_gt_max_sub_half_iff _ D (fun i => hd i (x i) (y i))

end ProductMaximum

/-- Globally distinct center labels need not give distinct balls. Private
witnesses instead force the realization to be injective on a selected minimal
cover. The test may mean membership, nonmembership, or any ball-only test. -/
theorem minimalCover_realization_injOn {X C B : Type*}
    (realize : C → B) (test : X → B → Prop) (S : Finset C)
    (hS : HellyCapacity.IsMinimalCover (fun x c => test x (realize c)) S) :
    Set.InjOn realize (S : Set C) := by
  intro c hc c' hc' heq
  obtain ⟨x,hx,hprivate⟩ := hS.2 c hc
  exact (hprivate c' hc' (by change test x (realize c'); rw [← heq]; exact hx)).symm

theorem minimalCover_realization_image {X C B : Type*} [DecidableEq B]
    (realize : C → B) (test : X → B → Prop) (S : Finset C)
    (hS : HellyCapacity.IsMinimalCover (fun x c => test x (realize c)) S) :
    HellyCapacity.IsMinimalCover test (S.image realize) ∧ (S.image realize).card = S.card := by
  refine ⟨⟨?_,?_⟩,Finset.card_image_of_injOn (minimalCover_realization_injOn realize test S hS)⟩
  · intro x
    obtain ⟨c,hc,hxc⟩ := hS.1 x
    exact ⟨realize c,Finset.mem_image_of_mem _ hc,hxc⟩
  · intro b hb
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x,hxc,hprivate⟩ := hS.2 c hc
    refine ⟨x,hxc,?_⟩
    intro b' hb' hxb'
    obtain ⟨c',hc',rfl⟩ := Finset.mem_image.mp hb'
    exact congrArg realize (hprivate c' hc' hxb')

section ExactRelation
variable {I X Y X' Y' : Type*}

def coordNat (D : X → Y → I → ℕ) (b : I → ℕ) : X → Y → Prop :=
  fun x y => ∀ i, D x y i ≤ b i

def coordStrict (V : X' → Y' → I → ℝ) (τ : I → ℝ) : X' → Y' → Prop :=
  fun x y => ∀ i, V x y i < τ i

theorem coord_equiv (D : X → Y → I → ℕ) (b : I → ℕ)
    (V : X' → Y' → I → ℝ) (τ s o : I → ℝ) (eX : X ≃ X') (eY : Y ≃ Y')
    (hs : ∀ i, 0 < s i)
    (hV : ∀ x y i, V (eX x) (eY y) i = o i + s i * (D x y i : ℝ))
    (hτ : ∀ i, τ i = o i + s i * ((b i : ℝ)+1/2)) (x : X) (y : Y) :
    coordNat D b x y ↔ coordStrict V τ (eX x) (eY y) := by
  unfold coordNat coordStrict
  apply forall_congr'
  intro i
  rw [hV,hτ,add_lt_add_iff_left,mul_lt_mul_iff_of_pos_left (hs i)]
  exact nat_le_iff_cast_lt_half (D x y i) (b i)

theorem threshold_hNum_eq [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (D : X → Y → I → ℕ) (b : I → ℕ)
    (V : X' → Y' → I → ℝ) (τ s o : I → ℝ) (eX : X ≃ X') (eY : Y ≃ Y')
    (hs : ∀ i, 0 < s i)
    (hV : ∀ x y i, V (eX x) (eY y) i = o i + s i * (D x y i : ℝ))
    (hτ : ∀ i, τ i = o i + s i * ((b i : ℝ)+1/2)) :
    HellyCapacity.hNum (coordNat D b) = HellyCapacity.hNum (coordStrict V τ) :=
  HellyCapacity.hNum_eq_of_equiv eX eY (coord_equiv D b V τ s o eX eY hs hV hτ)

end ExactRelation
end HellyMetricDictionary

#print axioms HellyMetricDictionary.sum_gt_max_sub_half_iff
#print axioms HellyMetricDictionary.minimalCover_realization_image
#print axioms HellyMetricDictionary.threshold_hNum_eq
