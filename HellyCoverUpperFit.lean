module
public import HellyCountingFit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
@[expose] public section



namespace HellyCoverUpperFit
open Finset
open scoped BigOperators

variable {X Y K : Type*} [Field K]

structure FitsWidth (K : Type*) [Field K] (R : X → Y → Prop) (r : ℕ) where
  L : X → Fin r → K
  V : Fin r → Y → K
  support : ∀ x y, (∑ a, L x a * V a y) ≠ 0 ↔ R x y

def Tensor (R : X → Y → Prop) (n : ℕ) (x : Fin n → X) (y : Fin n → Y) : Prop :=
  ∀ i, R (x i) (y i)

def Covers (R : X → Y → Prop) (D : Finset Y) : Prop :=
  ∀ x, ∃ y ∈ D, R x y

def MinimalCover (R : X → Y → Prop) (D : Finset Y) : Prop :=
  Covers R D ∧ ∀ C ⊂ D, ¬ Covers R C

noncomputable def FitsWidth.tensor {R : X → Y → Prop} {r : ℕ}
    (f : FitsWidth K R r) (n : ℕ) : FitsWidth K (Tensor R n) (r^n) := by
  classical
  let slot : Fin (r^n) ≃ (Fin n → Fin r) :=
    Fintype.equivOfCardEq (by simp )
  let U (x : Fin n → X) (a : Fin (r^n)) : K := ∏ p : Fin n, f.L (x p) (slot a p)
  let W (a : Fin (r^n)) (y : Fin n → Y) : K := ∏ p : Fin n, f.V (slot a p) (y p)
  refine ⟨U,W,?_⟩
  intro x y
  have hh : (∑ a, U x a * W a y) =
      ∏ p : Fin n, ∑ b : Fin r, f.L (x p) b * f.V b (y p) := by
    calc
      (∑ a, U x a * W a y) = ∑ a : Fin n → Fin r,
          (∏ p : Fin n, f.L (x p) (a p)) * (∏ p : Fin n, f.V (a p) (y p)) :=
        Fintype.sum_equiv slot _ _ (fun _ => rfl)
      _ = ∑ a : Fin n → Fin r, ∏ p : Fin n, f.L (x p) (a p) * f.V (a p) (y p) := by
        simp only [Finset.prod_mul_distrib]
      _ = _ := (Fintype.prod_sum (fun (p : Fin n) (b : Fin r) =>
        f.L (x p) b * f.V b (y p))).symm
  rw [hh, Finset.prod_ne_zero_iff]
  constructor
  · intro h p
    exact (f.support _ _).mp (h p (Finset.mem_univ p))
  · intro h p _
    exact (f.support _ _).mpr (h p)

theorem private_of_minimal {R : X → Y → Prop} {D : Finset Y}
    (hD : MinimalCover R D) {c : Y} (hc : c ∈ D) :
    ∃ x, R x c ∧ ∀ y ∈ D, y ≠ c → ¬ R x y := by
  classical
  have hnot : ¬ Covers R (D.erase c) := hD.2 _ (Finset.erase_ssubset hc)
  have hbad : ∃ x, ¬ ∃ y ∈ D.erase c, R x y := by
    by_contra hn
    apply hnot
    intro x
    exact Classical.not_not.mp (fun h => hn ⟨x,h⟩)
  obtain ⟨x,hx⟩ := hbad
  obtain ⟨y,hy,hxy⟩ := hD.1 x
  have he : y = c := by
    by_contra hn
    exact hx ⟨y,Finset.mem_erase.mpr ⟨hn,hy⟩,hxy⟩
  refine ⟨x,he ▸ hxy,?_⟩
  intro z hz hzc hxz
  exact hx ⟨z,Finset.mem_erase.mpr ⟨hzc,hz⟩,hxz⟩

theorem triangular_template_le_width [Fintype K] {R : X → Y → Prop} {r s : ℕ}
    (f : FitsWidth K R r) (a : Fin s → X) (b : Fin s → Y)
    (hdiag : ∀ i, R (a i) (b i))
    (hupperzero : ∀ i j : Fin s, i.val < j.val → ¬ R (a i) (b j)) : s ≤ r := by
  classical
  apply HellyCountingFit.triangular_fit_width_le
    (fun i k => f.L (a i) k) (fun k j => f.V k (b j))
  · intro i
    exact (f.support _ _).mpr (hdiag i)
  · intro i j hij
    by_contra hn
    exact hupperzero i j hij ((f.support _ _).mp hn)

theorem minimal_cover_le_width [Fintype K] {R : X → Y → Prop} {r : ℕ}
    (f : FitsWidth K R r) (D : Finset Y) (hD : MinimalCover R D) : D.card ≤ r := by
  classical
  let c : Fin D.card ≃ D := Fintype.equivOfCardEq (by simp)
  have hx (i : Fin D.card) :=
    private_of_minimal hD (c i).2
  let x : Fin D.card → X := fun i => Classical.choose (hx i)
  have hpriv (i : Fin D.card) := Classical.choose_spec (hx i)
  apply triangular_template_le_width f x (fun i => (c i).1)
  · intro i
    exact (hpriv i).1
  · intro i j hij
    apply (hpriv i).2 (c j).1 (c j).2
    intro he
    have hji : j = i := c.injective (Subtype.ext he)
    exact (Nat.ne_of_lt hij) (congrArg Fin.val hji.symm)

noncomputable def upperCoverNumber [Fintype Y] (R : X → Y → Prop) : ℕ := by
  classical
  exact ((univ : Finset Y).powerset.filter (MinimalCover R)).sup Finset.card

theorem upperCoverNumber_le_width [Fintype K] [Fintype Y] {R : X → Y → Prop} {r : ℕ}
    (f : FitsWidth K R r) : upperCoverNumber R ≤ r := by
  classical
  unfold upperCoverNumber
  apply Finset.sup_le
  intro D hD
  exact minimal_cover_le_width f D (Finset.mem_filter.mp hD).2

theorem upperCoverNumber_tensor_bound [Fintype K] [Fintype Y] {R : X → Y → Prop} {r : ℕ}
    (f : FitsWidth K R r) (n : ℕ) : upperCoverNumber (Tensor R n) ≤ r^n :=
  upperCoverNumber_le_width (f.tensor n)

#print axioms FitsWidth.tensor
#print axioms private_of_minimal
#print axioms triangular_template_le_width
#print axioms upperCoverNumber_tensor_bound
end HellyCoverUpperFit
