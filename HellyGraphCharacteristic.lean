module
public import HellyGraphIntegerCertificate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum
@[expose] public section



namespace HellyGraphCharacteristic
open HellyShrikhandeRook HellyGraphSpectrumFinite HellyGraphIntegerCertificate
open scoped BigOperators

abbrev M := Matrix Vertex Vertex ℚ

def P : M := fun i j => pInt i j
def Q : M := fun i j => (qInt i j : ℚ) / 256

def adj (move : Nat → Bool) : M := fun i j => (entry move i j : ℚ)

theorem pq : P * Q = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [P, Q, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  by_cases h : i = j
  · subst i
    have hh := (verifyBoth j j).1
    simp at hh ⊢
    have hr : (∑ k : Vertex, (pInt j k : ℚ) * (qInt k j : ℚ)) = 256 := by exact_mod_cast hh
    rw [hr]
    norm_num
  · have hh := (verifyBoth i j).1
    simp only [h, ite_false] at hh ⊢
    have hr : (∑ k : Vertex, (pInt i k : ℚ) * (qInt k j : ℚ)) = 0 := by exact_mod_cast hh
    rw [hr, zero_mul]

theorem qp : Q * P = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [P, Q, div_eq_mul_inv, mul_right_comm, ← Finset.sum_mul]
  by_cases h : i = j
  · subst i
    have hh := (verifyBoth j j).2.1
    simp at hh ⊢
    have hr : (∑ k : Vertex, (qInt j k : ℚ) * (pInt k j : ℚ)) = 256 := by exact_mod_cast hh
    rw [hr]
    norm_num
  · have hh := (verifyBoth i j).2.1
    simp only [h, ite_false] at hh ⊢
    have hr : (∑ k : Vertex, (qInt i k : ℚ) * (pInt k j : ℚ)) = 0 := by exact_mod_cast hh
    rw [hr, zero_mul]

theorem entwines : adj rookMove * P = P * adj shrMove := by
  ext i j
  simp only [Matrix.mul_apply, P, adj]
  exact_mod_cast (verifyBoth i j).2.2

theorem charpoly_of_intertwine {A B : M} (h : B * P = P * A) :
    A.charpoly = B.charpoly := by
  have hA : Q * (B * P) = A := by rw [h, ← mul_assoc, qp, one_mul]
  have hB : (B * P) * Q = B := by rw [mul_assoc, pq, mul_one]
  calc
    A.charpoly = (Q * (B * P)).charpoly := congrArg Matrix.charpoly hA.symm
    _ = ((B * P) * Q).charpoly := Matrix.charpoly_mul_comm Q (B * P)
    _ = B.charpoly := congrArg Matrix.charpoly hB

/-- Equality of the exact rational adjacency characteristic polynomials. -/
theorem adjacency_charpoly_eq : (adj shrMove).charpoly = (adj rookMove).charpoly :=
  charpoly_of_intertwine entwines

def laplacian (move : Nat → Bool) : M := (6 : ℚ) • (1 : M) - adj move

/-- Equality of the exact rational combinatorial Laplacian characteristic polynomials. -/
theorem laplacian_charpoly_eq : (laplacian shrMove).charpoly = (laplacian rookMove).charpoly := by
  apply charpoly_of_intertwine
  simp only [laplacian, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, entwines]

#print axioms adjacency_charpoly_eq
#print axioms laplacian_charpoly_eq
end HellyGraphCharacteristic
