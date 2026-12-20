module
public import HellyCapacity.Theorem1
public import HellyCanonicalFiniteBridge
@[expose] public section


namespace HellyExactGraphCapacity
open HellyCapacity
open HellyCanonicalFiniteBridge
open HellyPaperFiniteLower (rookRel shrRel shrReceiver shrCenter)
open HellyShrikhandeRook (rookFar shrFar)
noncomputable section

theorem CH_le_nat_of_power {X Y : Type*} [Fintype X] [Fintype Y]
    (K : X → Y → Prop) (q : ℕ) (h : ∀ n, hN K n ≤ q^n) :
    CH K ≤ (q : ℝ) := by
  unfold CH capacity
  apply ciSup_le
  intro n
  unfold root
  have hn : (hN K (n+1) : ℝ) ≤ (q : ℝ)^(n+1) := by exact_mod_cast h (n+1)
  calc
    _ ≤ ((q : ℝ)^(n+1)) ^ (((n+1 : ℕ) : ℝ)⁻¹) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hn (by positivity)
    _ = (q : ℝ) := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.succ_ne_zero n)

theorem rook_noEmpty : NoEmptyRow rookRel := by
  unfold NoEmptyRow rookRel
  decide

theorem shr_noEmpty : NoEmptyRow shrRel := by
  unfold NoEmptyRow shrRel
  decide

theorem shr_clutter : ClutterReduced shrRel := by
  unfold ClutterReduced shrRel
  decide

theorem shr_triangle : IsLowerTriangular shrRel shrReceiver shrCenter := by
  unfold IsLowerTriangular shrRel
  decide

theorem rook_capacity : CH rookRel = 4 := by
  apply le_antisymm
  · exact CH_le_nat_of_power rookRel 4 (fun n => (rook_hN_eq n).le)
  · have h := (supermult_hN rook_noEmpty).le_capacity_pow (n := 1) (by decide)
    change (hN rookRel 1 : ℝ) ≤ CH rookRel ^ 1 at h
    have he : hN rookRel 1 = 4 := rook_hN_eq 1
    rw [he, pow_one] at h
    exact h

theorem shrikhande_capacity : CH shrRel = 6 := by
  exact le_antisymm (CH_le_nat_of_power shrRel 6 shr_hN_upper)
     (natCast_le_CH_of_template shr_noEmpty shr_clutter shr_triangle)

#print axioms HellyExactGraphCapacity.rook_capacity
#print axioms HellyExactGraphCapacity.shrikhande_capacity
end
end HellyExactGraphCapacity
