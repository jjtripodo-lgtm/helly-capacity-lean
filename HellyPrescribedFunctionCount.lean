module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.SetTheory.Cardinal.Finite
@[expose] public section



namespace HellyPrescribedFunctionCount
open scoped BigOperators

variable {P I : Type*} {q : I → ℕ}

abbrev Slots (q : I → ℕ) := Σ i : I, Fin (q i)

def Numberable (P : Type*) (q : I → ℕ) :=
  {g : P → I // ∃ a : P ≃ Slots q, ∀ p, g p = (a p).1}

def Prescribed (P : Type*) (q : I → ℕ) :=
  {g : P → I // ∀ i : I, Nat.card {p : P // g p = i} = q i}

def toNumberable (e : P ≃ Slots q) : Numberable P q :=
  ⟨fun p => (e p).1, ⟨e,fun _ => rfl⟩⟩

theorem label_of_numbering {g : Numberable P q}
    (a : {e : P ≃ Slots q // toNumberable e = g}) (p : P) :
    (a.1 p).1 = g.1 p :=
  congrArg (fun b : Numberable P q => b.1 p) a.2

theorem slot_eta {s : Slots q} {i : I} (h : s.1 = i) :
    (⟨i, cast (congrArg (fun j => Fin (q j)) h) s.2⟩ : Slots q) = s := by
  cases h
  cases s
  rfl

theorem cast_slot {s : Slots q} {i : I} {j : Fin (q i)}
    (h : s.1 = i) (hs : s = ⟨i,j⟩) :
    cast (congrArg (fun z => Fin (q z)) h) s.2 = j := by
  subst s
  rfl

def relabelFiber (g : P → I) (a : P ≃ Slots q)
    (ha : ∀ p, (a p).1 = g p) (i : I) : {p // g p = i} ≃ Fin (q i) where
  toFun p := cast (congrArg (fun j => Fin (q j)) ((ha p.1).trans p.2)) (a p.1).2
  invFun j := ⟨a.symm ⟨i,j⟩, (ha _).symm.trans (by simp)⟩
  left_inv p := by
    apply Subtype.ext
    apply a.injective
    rw [a.apply_symm_apply]
    exact slot_eta ((ha p.1).trans p.2)
  right_inv j := by
    have h := a.apply_symm_apply (⟨i,j⟩ : Slots q)
    have hf : (a (a.symm ⟨i,j⟩)).1 = i := congrArg Sigma.fst h
    exact cast_slot hf h

def assembleNumbering (g : P → I) (w : ∀ i, {p // g p = i} ≃ Fin (q i)) :
    P ≃ Slots q :=
  (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight w)

def numberingEquiv (g : Numberable P q) :
    {a : P ≃ Slots q // toNumberable a = g} ≃
      ((i : I) → {p // g.1 p = i} ≃ Fin (q i)) where
  toFun a i := relabelFiber g.1 a.1 (label_of_numbering a) i
  invFun w := ⟨assembleNumbering g.1 w, Subtype.ext (by funext p; rfl)⟩
  left_inv a := by
    apply Subtype.ext
    apply Equiv.ext
    intro p
    exact slot_eta (label_of_numbering a p)
  right_inv w := by
    funext i
    apply Equiv.ext
    rintro ⟨p,hp⟩
    subst i
    rfl

theorem denominator_pos [Fintype I] :
    0 < ∏ i : I, (q i).factorial := by
  classical
  have hp (s : Finset I) : 0 < ∏ i ∈ s, (q i).factorial := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi]
      exact Nat.mul_pos (Nat.factorial_pos _) ih
  exact hp Finset.univ

theorem card_numberable_of_equiv [Finite P] [Fintype I]
    (e : P ≃ Slots q) :
    Nat.card (Numberable P q) = (Nat.card P).factorial / (∏ i : I, (q i).factorial) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  let : Fintype (Numberable P q) := by unfold Numberable; infer_instance
  have hf (g : Numberable P q) :
      Fintype.card {a : P ≃ Slots q // toNumberable a = g} =
        ∏ i : I, (q i).factorial := by
    have hquota (i : I) : Fintype.card ({p // g.1 p = i} ≃ Fin (q i)) = (q i).factorial := by
      obtain ⟨a,ha⟩ := g.2
      let b := relabelFiber g.1 a (fun p => (ha p).symm) i
      rw [Fintype.card_equiv b,Fintype.card_congr b,Fintype.card_fin]
    rw [Fintype.card_congr (numberingEquiv g),Fintype.card_pi]
    simp only [hquota]
  have hsum : Fintype.card (P ≃ Slots q) =
      ∑ g : Numberable P q, Fintype.card {a : P ≃ Slots q // toNumberable a = g} := by
    calc
      Fintype.card (P ≃ Slots q) =
          Fintype.card (Σ g : Numberable P q, {a : P ≃ Slots q // toNumberable a = g}) :=
        (Fintype.card_congr (Equiv.sigmaFiberEquiv (toNumberable (P := P) (q := q)))).symm
      _ = _ := Fintype.card_sigma
  rw [Fintype.card_equiv e] at hsum
  simp only [hf,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  simp only [Nat.card_eq_fintype_card]
  exact (Nat.div_eq_of_eq_mul_left (denominator_pos (q := q)) hsum).symm

theorem numberable_iff_fiber_cards [Finite P] (g : P → I) :
    (∃ a : P ≃ Slots q, ∀ p, g p = (a p).1) ↔
      (∀ i : I, Nat.card {p : P // g p = i} = q i) := by
  classical
  constructor
  · rintro ⟨a,ha⟩ i
    exact (Nat.card_congr (relabelFiber g a (fun p => (ha p).symm) i)).trans (by simp)
  · intro h
    let pick (i : I) : {p : P // g p = i} ≃ Fin (q i) := by
      letI : Fintype {p : P // g p = i} := Fintype.ofFinite _
      apply Fintype.equivOfCardEq
      simpa only [Nat.card_eq_fintype_card,Fintype.card_fin] using h i
    exact ⟨assembleNumbering g pick,fun _ => rfl⟩

def prescribedEquiv [Finite P] : Prescribed P q ≃ Numberable P q where
  toFun g := ⟨g.1,(numberable_iff_fiber_cards g.1).mpr g.2⟩
  invFun g := ⟨g.1,(numberable_iff_fiber_cards g.1).mp g.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

/-- Arbitrary labelled quota vector, with the only compatibility premise
that the sum of the quotas equals the domain size. Zero quotas are permitted. -/
theorem card_prescribed_of_total [Finite P] [Fintype I]
    (h : Nat.card P = ∑ i : I, q i) :
    Nat.card (Prescribed P q) = (Nat.card P).factorial / (∏ i : I, (q i).factorial) := by
  classical
  let : Fintype P := Fintype.ofFinite P
  have hc : Fintype.card P = Fintype.card (Slots q) := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_sigma,Fintype.card_fin] using h
  exact (Nat.card_congr (prescribedEquiv (P := P) (q := q))).trans
    (card_numberable_of_equiv (Fintype.equivOfCardEq hc))

#print axioms numberable_iff_fiber_cards
#print axioms card_prescribed_of_total
end HellyPrescribedFunctionCount
