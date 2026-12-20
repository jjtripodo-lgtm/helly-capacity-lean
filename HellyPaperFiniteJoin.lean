module
public import HellyPaperFiniteLower
public import HellyPaperFiniteFits
@[expose] public section



namespace HellyPaperFiniteJoin

theorem card_le_upper {n : ℕ}
    (R : HellyPaperFiniteLower.Vertex → HellyPaperFiniteLower.Vertex → Prop)
    (D : Finset (Fin n → HellyPaperFiniteLower.Vertex))
    (hcover : HellyProtectedPrune.Covers (HellyClutterArbitraryQuota.TensorPow R n) D)
    (hmin : ∀ B : Finset (Fin n → HellyPaperFiniteLower.Vertex),
      B ⊂ D → ¬ HellyProtectedPrune.Covers (HellyClutterArbitraryQuota.TensorPow R n) B) :
    D.card ≤ HellyCoverUpperFit.upperCoverNumber (HellyCoverUpperFit.Tensor R n) := by
  classical
  unfold HellyCoverUpperFit.upperCoverNumber
  apply Finset.le_sup (f := Finset.card)
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hcover, hmin⟩

theorem rook_exact (n : ℕ) :
    HellyCoverUpperFit.upperCoverNumber
      (HellyCoverUpperFit.Tensor HellyPaperFiniteFits.rookRel n) = 4^n := by
  apply Nat.le_antisymm (HellyPaperFiniteFits.rook_cover_upper n)
  obtain ⟨D,hcov,hmin,hcard⟩ := HellyPaperFiniteLower.rook_power_minimal_cover_lower n
  have h := card_le_upper HellyPaperFiniteLower.rookRel D hcov hmin
  exact hcard ▸ h

theorem shr_multinomial_at_six_m (m : ℕ) :
    (6*m).factorial / m.factorial^6 ≤
      HellyCoverUpperFit.upperCoverNumber
        (HellyCoverUpperFit.Tensor HellyPaperFiniteFits.shrRel (6*m)) := by
  obtain ⟨D,hcov,hmin,hcard⟩ := HellyPaperFiniteLower.shr_power_minimal_cover_lower m
  exact hcard.trans (card_le_upper HellyPaperFiniteLower.shrRel D hcov hmin)

theorem shr_upper_all_n (n : ℕ) :
    HellyCoverUpperFit.upperCoverNumber
      (HellyCoverUpperFit.Tensor HellyPaperFiniteFits.shrRel n) ≤ 6^n :=
  HellyPaperFiniteFits.shr_cover_upper n

#print axioms rook_exact
#print axioms shr_multinomial_at_six_m
#print axioms shr_upper_all_n
end HellyPaperFiniteJoin
