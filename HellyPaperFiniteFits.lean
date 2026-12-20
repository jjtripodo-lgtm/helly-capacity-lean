module
public import HellyShrikhandeRookFinite
public import HellyF4Minimal
public import HellyCoverUpperFit
public import Mathlib.Algebra.BigOperators.Fin
@[expose] public section



namespace HellyPaperFiniteFits
open HellyShrikhandeRook HellyF4Minimal HellyCoverUpperFit
open scoped BigOperators
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Vertex := Fin 16

def shrRel (x y : Vertex) : Prop := shrFar x.val y.val = true
def rookRel (x y : Vertex) : Prop := rookFar x.val y.val = true

local instance coefficientFintype : Fintype K where
  elems := {.z,.o,.two,.three}
  complete w := by cases w <;> simp

theorem paper_data (x y : Vertex) :
    (schrFit x.val y.val != 0) = shrFar x.val y.val ∧
      schrFit x.val y.val = fitViaSix x.val y.val := by
  have h := recorded_fits_and_factorization
  unfold validFits at h
  have hx := List.all_eq_true.mp h x.val (by simp [V,x.isLt])
  have hxy := List.all_eq_true.mp hx y.val (by simp [V,y.isLt])
  have hab := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hxy).1
  exact ⟨beq_iff_eq.mp hab.1,beq_iff_eq.mp hab.2⟩

theorem bDigit_lt4 : ∀ x y : Vertex, schrFit x.val y.val < 4 := by decide
theorem mDigit_lt4 : ∀ (i : Fin 6) (y : Vertex),
    ((basis.getD i.val #[]).getD y.val 0) < 4 := by decide

theorem fin6_sum (f : ℕ → K) :
    (∑ i : Fin 6, f i.val) = (L.map f).sum := by
  have h : L = [0,1,2,3,4,5] := by decide
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Nat.reduceAdd, h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

theorem reconstructed_dot (x y : Vertex) :
    (∑ i : Fin 6,
      decode (schrFit x.val i.val) * decode ((basis.getD i.val #[]).getD y.val 0)) =
      decode (schrFit x.val y.val) := by
  have hU : ∀ j ∈ L, schrFit x.val j < 4 := by
    intro j hj
    have hj' : j < 6 := by simpa [L] using hj
    exact bDigit_lt4 x ⟨j, hj'.trans (by decide)⟩
  have hV : ∀ j ∈ L, ((basis.getD j #[]).getD y.val 0) < 4 := by
    intro j hj
    have hj' : j < 6 := by simpa [L] using hj
    exact mDigit_lt4 ⟨j,hj'⟩ y
  have h := decode_dot_fold (schrFit x.val) (fun j => (basis.getD j #[]).getD y.val 0)
    L hU hV 0 (by decide)
  rw [fin6_sum (fun j => decode (schrFit x.val j) *
    decode ((basis.getD j #[]).getD y.val 0))]
  rw [(paper_data x y).2]
  change decode (fitViaSix x.val y.val) =
    decode 0 + (L.map fun j => decode (schrFit x.val j) *
      decode ((basis.getD j #[]).getD y.val 0)).sum at h
  rw [show decode 0 = (0 : K) from rfl,zero_add] at h
  exact h.symm

/-- Physical paper fit B[x,j]·M[j,y] with its exact zero/nonzero support. -/
def shrFitSix : FitsWidth K shrRel 6 where
  L x i := decode (schrFit x.val i.val)
  V i y := decode ((basis.getD i.val #[]).getD y.val 0)
  support x y := by
    change (∑ i : Fin 6, decode (schrFit x.val i.val) *
      decode ((basis.getD i.val #[]).getD y.val 0)) ≠ 0 ↔ _
    rw [reconstructed_dot, decode_nonzero (bDigit_lt4 x y)]
    have h := (paper_data x y).1
    change schrFit x.val y.val ≠ 0 ↔ shrFar x.val y.val = true
    constructor
    · intro hn
      have hh : (schrFit x.val y.val != 0) = true := by simpa using hn
      exact h.symm.trans hh
    · intro hf
      simpa using h.trans hf

theorem decode_fin4_inj : Function.Injective (fun a : Fin 4 => decode a.val) := by
  intro x y he
  apply Fin.ext
  have hh := congrArg encode he
  simpa only [encode_decode x.isLt, encode_decode y.isLt] using hh

theorem rook_two_dot (a b : K) :
    (∑ j : Fin 2, (if j.val = 0 then a else 1) *
      (if j.val = 0 then 1 else -b)) = a - b := by
  simp [Fin.sum_univ_succ, sub_eq_add_neg]

/-- The one-coordinate inequality relation on four symbols has factor width 2. -/
def neqFitTwo : FitsWidth K (fun x y : Fin 4 => x ≠ y) 2 where
  L x j := if j.val = 0 then decode x.val else 1
  V j y := if j.val = 0 then 1 else -decode y.val
  support x y := by
    change (∑ j : Fin 2, (if j.val = 0 then decode x.val else 1) *
      (if j.val = 0 then 1 else -decode y.val)) ≠ 0 ↔ x ≠ y
    rw [rook_two_dot]
    constructor
    · intro hn he
      subst y
      exact hn (sub_self _)
    · intro hn he
      exact hn (decode_fin4_inj (sub_eq_zero.mp he))

def rookCoords (x : Vertex) (i : Fin 2) : Fin 4 :=
  ⟨(if i.val = 0 then x.val / 4 else x.val % 4) % 4, Nat.mod_lt _ (by decide)⟩

theorem rook_coordinate_support : ∀ x y : Vertex,
    (∀ i : Fin 2, rookCoords x i ≠ rookCoords y i) ↔
      rookFar x.val y.val = true := by decide

/-- Pull back the two-coordinate product along the literal paper labels. -/
noncomputable def rookFitFour : FitsWidth K rookRel 4 := by
  let f := neqFitTwo.tensor 2
  refine ⟨fun x => f.L (rookCoords x),fun i y => f.V i (rookCoords y),?_⟩
  intro x y
  exact (f.support (rookCoords x) (rookCoords y)).trans (rook_coordinate_support x y)

theorem shr_cover_upper (n : ℕ) : upperCoverNumber (Tensor shrRel n) ≤ 6^n :=
  upperCoverNumber_tensor_bound shrFitSix n

theorem rook_cover_upper (n : ℕ) : upperCoverNumber (Tensor rookRel n) ≤ 4^n :=
  upperCoverNumber_tensor_bound rookFitFour n

#print axioms shrFitSix
#print axioms rookFitFour
#print axioms shr_cover_upper
#print axioms rook_cover_upper
end HellyPaperFiniteFits
