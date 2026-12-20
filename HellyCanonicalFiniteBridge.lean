module
public import HellyCapacity.Basic
public import HellyPaperFiniteJoin
@[expose] public section



namespace HellyCanonicalFiniteBridge

theorem minimal_iff {X Y : Type*} [DecidableEq Y] (R : X → Y → Prop) (D : Finset Y) :
    HellyCoverUpperFit.MinimalCover R D ↔ HellyCapacity.IsMinimalCover R D := by
  constructor
  · rintro ⟨hc, hm⟩
    refine ⟨hc, ?_⟩
    intro c hcD
    by_contra hn
    apply hm (D.erase c) (Finset.erase_ssubset hcD)
    intro w
    obtain ⟨j,hj,hR⟩ := hc w
    by_cases hjc : j = c
    · subst j
      by_contra hnone
      apply hn
      exact ⟨w,hR,fun j hjD hRj => by
        by_contra hne
        exact hnone ⟨j,Finset.mem_erase.mpr ⟨hne,hjD⟩,hRj⟩⟩
    · exact ⟨j,Finset.mem_erase.mpr ⟨hjc,hj⟩,hR⟩
  · rintro ⟨hc, hp⟩
    refine ⟨hc, ?_⟩
    intro B hBD hB
    obtain ⟨hsub,hne⟩ := Finset.ssubset_iff_subset_ne.mp hBD
    apply hne
    apply Finset.Subset.antisymm hsub
    intro c hcD
    obtain ⟨w,_,hw⟩ := hp c hcD
    obtain ⟨j,hj,hRj⟩ := hB w
    have he : j = c := hw j (hsub hj) hRj
    simpa only [he] using hj

theorem upper_eq_hNum {X Y : Type*} [Fintype Y] (R : X → Y → Prop) :
    HellyCoverUpperFit.upperCoverNumber R = HellyCapacity.hNum R := by
  classical
  unfold HellyCoverUpperFit.upperCoverNumber HellyCapacity.hNum
  congr 1
  ext D
  simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_univ,Finset.subset_univ,true_and]
  exact minimal_iff R D

theorem rook_hN_eq (n : ℕ) :
    HellyCapacity.hN HellyPaperFiniteFits.rookRel n = 4^n := by
  unfold HellyCapacity.hN
  rw [← upper_eq_hNum]
  exact HellyPaperFiniteJoin.rook_exact n

theorem shr_hN_upper (n : ℕ) :
    HellyCapacity.hN HellyPaperFiniteFits.shrRel n ≤ 6^n := by
  unfold HellyCapacity.hN
  rw [← upper_eq_hNum]
  exact HellyPaperFiniteJoin.shr_upper_all_n n

theorem shr_hN_multinomial (m : ℕ) :
    (6*m).factorial / m.factorial^6 ≤ HellyCapacity.hN HellyPaperFiniteFits.shrRel (6*m) := by
  unfold HellyCapacity.hN
  rw [← upper_eq_hNum]
  exact HellyPaperFiniteJoin.shr_multinomial_at_six_m m

#print axioms upper_eq_hNum
#print axioms rook_hN_eq
#print axioms shr_hN_upper
#print axioms shr_hN_multinomial
end HellyCanonicalFiniteBridge
