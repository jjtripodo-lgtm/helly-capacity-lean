module
public import HellyCapacity.Lemma11
public import HellyCapacity.Clutter
public import HellyCapacity.Fekete
@[expose] public section




open Filter Topology Set

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

namespace HellyCapacity

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- `𝒞_H(K) = lim h_N(K)^{1/N}`. -/
def CH (K : X → Y → Prop) : ℝ := capacity (hN K)
/-- `𝓜(K) = lim m_N(K)^{1/N}`. -/
def MM (K : X → Y → Prop) : ℝ := capacity (mN K)
/-- `𝒯(K) = lim t_N(K)^{1/N}`. -/
def TT (K : X → Y → Prop) : ℝ := capacity (tN K)

variable {K : X → Y → Prop}

theorem supermult_hN [Nonempty X] (hK : NoEmptyRow K) : Supermult (hN K) (Fintype.card X) :=
  ⟨one_le_hN K hK, hN_mul_le_add K,
    fun n => (hN_le_mN K n).trans ((mN_le_tN K n).trans (tN_le_pow K n))⟩

theorem supermult_mN [Nonempty X] (hK : NoEmptyRow K) : Supermult (mN K) (Fintype.card X) :=
  ⟨fun n => (one_le_hN K hK n).trans (hN_le_mN K n), mN_mul_le_add K,
    fun n => (mN_le_tN K n).trans (tN_le_pow K n)⟩

theorem supermult_tN [Nonempty X] (hK : NoEmptyRow K) : Supermult (tN K) (Fintype.card X) :=
  ⟨fun n => (one_le_hN K hK n).trans ((hN_le_mN K n).trans (mN_le_tN K n)), tN_mul_le_add K,
    tN_le_pow K⟩

/-- **Lemma 0.1 (1)–(2).**  For `K` with no empty row: `1 ≤ h_N ≤ m_N ≤ t_N ≤ |X|^N`,
the three normalised sequences converge to `CH K`, `MM K`, `TT K` (their suprema over
`N ≥ 1`), and `CH K ≤ MM K ≤ TT K`. -/
theorem lemma_0_1 [Nonempty X] (hK : NoEmptyRow K) :
    (∀ N, 1 ≤ hN K N ∧ hN K N ≤ mN K N ∧ mN K N ≤ tN K N ∧ tN K N ≤ Fintype.card X ^ N) ∧
    (∀ a b, hN K a * hN K b ≤ hN K (a + b) ∧ mN K a * mN K b ≤ mN K (a + b) ∧
      tN K a * tN K b ≤ tN K (a + b)) ∧
    Tendsto (fun N : ℕ => (hN K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) ∧
    Tendsto (fun N : ℕ => (mN K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (MM K)) ∧
    Tendsto (fun N : ℕ => (tN K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (TT K)) ∧
    CH K ≤ MM K ∧ MM K ≤ TT K :=
  ⟨fun N => ⟨one_le_hN K hK N, hN_le_mN K N, mN_le_tN K N, tN_le_pow K N⟩,
    fun a b => ⟨hN_mul_le_add K a b, mN_mul_le_add K a b, tN_mul_le_add K a b⟩,
    (supermult_hN hK).tendsto, (supermult_mN hK).tendsto, (supermult_tN hK).tendsto,
    capacity_mono (supermult_mN hK) (hN_le_mN K), capacity_mono (supermult_tN hK) (mN_le_tN K)⟩

/-- Elementary real-analysis step: if `k^M ≤ (M+1)^k q^M` for all `M ≥ 1`, then `k ≤ q`. -/
theorem natCast_le_of_pow_le {k : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ M : ℕ, 1 ≤ M → (k : ℝ) ^ M ≤ ((M : ℝ) + 1) ^ k * q ^ M) : (k : ℝ) ≤ q := by
  by_contra hlt
  push Not at hlt
  have hk : (0 : ℝ) < k := lt_of_le_of_lt hq hlt
  set ρ := q / k with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg hq hk.le
  have hρ1 : ρ < 1 := (div_lt_one hk).2 hlt
  have hlim := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (by rwa [abs_of_nonneg hρ0])).const_mul ((2 : ℝ) ^ k)
  rw [mul_zero] at hlim
  have hev := hlim.eventually (gt_mem_nhds one_pos)
  obtain ⟨M, hM⟩ := (hev.and (eventually_ge_atTop 1)).exists
  obtain ⟨hlt1, hM1⟩ := hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have h1 : (1 : ℝ) ≤ ((M : ℝ) + 1) ^ k * ρ ^ M := by
    have := h M hM1
    have hkM : (0 : ℝ) < (k : ℝ) ^ M := pow_pos hk M
    rw [hρ, div_pow, ← mul_div_assoc, le_div_iff₀ hkM, one_mul]
    exact this
  have h2 : ((M : ℝ) + 1) ^ k ≤ 2 ^ k * (M : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have h3 : ((M : ℝ) + 1) ^ k * ρ ^ M ≤ 2 ^ k * ((M : ℝ) ^ k * ρ ^ M) := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (pow_nonneg hρ0 M)
  linarith

/-- The key asymptotic step of Theorem 1: for a clutter-reduced `K` without empty rows,
`t_L(K)^{1/L} ≤ 𝒞_H(K)` for every `L ≥ 1`. -/
theorem root_tN_le_CH [Nonempty X] (hK0 : NoEmptyRow K) (hK : ClutterReduced K) {L : ℕ}
    (hL : L ≠ 0) : root (tN K) L ≤ CH K := by
  have hcr := clutterReduced_tensorPow K hK0 hK L
  obtain ⟨r, c, hT⟩ := exists_triangular_tNum (R := tensorPow K L)
  have hsm := supermult_hN hK0
  set cap := CH K with hcap
  have hcap0 : 0 ≤ cap := le_trans zero_le_one hsm.one_le_capacity
  have hcount : ∀ M : ℕ, 1 ≤ M →
      ((tN K L : ℕ) : ℝ) ^ M ≤ ((M : ℝ) + 1) ^ (tN K L) * (cap ^ L) ^ M := by
    intro M hM
    have h1 := pow_le_mul_hNum hcr hT M
    rw [hNum_tensorPow_tensorPow] at h1
    have h1' : ((tN K L : ℕ) : ℝ) ^ M ≤ ((M : ℝ) + 1) ^ (tN K L) * (hN K (M * L) : ℝ) := by
      exact_mod_cast h1
    have h2 := hsm.le_capacity_pow (n := M * L) (Nat.mul_ne_zero (by omega) hL)
    rw [mul_comm M L, pow_mul] at h2
    rw [mul_comm M L] at h1'
    exact h1'.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  have hk := natCast_le_of_pow_le (pow_nonneg hcap0 L) hcount
  calc root (tN K) L = ((tN K L : ℕ) : ℝ) ^ ((L : ℝ)⁻¹) := rfl
    _ ≤ (cap ^ L) ^ ((L : ℝ)⁻¹) := Real.rpow_le_rpow (Nat.cast_nonneg _) hk (by positivity)
    _ = cap := Real.pow_rpow_inv_natCast hcap0 hL

/-- **Corollary 1.2 (1).**  For a clutter-reduced `K` with no empty row,
`𝒞_H(K) = 𝓜(K) = 𝒯(K)`. -/
theorem CH_eq_MM_eq_TT_of_clutterReduced [Nonempty X] (hK0 : NoEmptyRow K)
    (hK : ClutterReduced K) : CH K = MM K ∧ MM K = TT K := by
  obtain ⟨-, -, -, -, -, h1, h2⟩ := lemma_0_1 hK0
  have h3 : TT K ≤ CH K := ciSup_le fun n => root_tN_le_CH hK0 hK (Nat.succ_ne_zero n)
  exact ⟨le_antisymm h1 (h2.trans h3), le_antisymm h2 (h3.trans h1)⟩

/-- **Theorem 1 (clutter-reduction equivalence law).**  For every finite Boolean relation
`K ⊆ X × Y` with `X` nonempty and no empty row, and every choice `S = X_min` of row-clutter
representatives, `𝒞_H(K) = 𝓜(cl K) = 𝒯(cl K)`; moreover all three normalised sequences
`h_N(K)^{1/N}`, `m_N(cl K)^{1/N}`, `t_N(cl K)^{1/N}` converge to this common value. -/
theorem clutter_equivalence [Nonempty X] (hK : NoEmptyRow K) {S : Finset X}
    (hS : IsRowClutterRep K S) :
    CH K = MM (clRel K S) ∧ MM (clRel K S) = TT (clRel K S) ∧
    Tendsto (fun N : ℕ => (hN K N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) ∧
    Tendsto (fun N : ℕ => (mN (clRel K S) N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) ∧
    Tendsto (fun N : ℕ => (tN (clRel K S) N : ℝ) ^ ((N : ℝ)⁻¹)) atTop (𝓝 (CH K)) := by
  have := hS.nonempty
  have hR0 : NoEmptyRow (clRel K S) := noEmptyRow_clRel hK
  have hCH : CH K = CH (clRel K S) := congrArg capacity (funext hS.hN_eq)
  obtain ⟨e1, e2⟩ := CH_eq_MM_eq_TT_of_clutterReduced hR0 hS.clutterReduced
  have hM : CH K = MM (clRel K S) := hCH.trans e1
  have hT : CH K = TT (clRel K S) := hM.trans e2
  refine ⟨hM, e2, (supermult_hN hK).tendsto, ?_, ?_⟩
  · rw [hM]; exact (supermult_mN hR0).tendsto
  · rw [hT]; exact (supermult_tN hR0).tendsto

/-- Theorem 1, quantitative part (counting form, all lengths): if `K` is clutter-reduced
without empty rows and `K^{⊗L}` contains a lower-triangular template of size `k`, then
`k^M ≤ (M+1)^k · h_{ML}(K)` for every `M`. -/
theorem pow_le_mul_hN_of_template (hK0 : NoEmptyRow K) (hK : ClutterReduced K) {L k : ℕ}
    {r : Fin k → (Fin L → X)} {c : Fin k → (Fin L → Y)}
    (hT : IsLowerTriangular (tensorPow K L) r c) (M : ℕ) :
    k ^ M ≤ (M + 1) ^ k * hN K (M * L) := by
  have h := pow_le_mul_hNum (clutterReduced_tensorPow K hK0 hK L) hT M
  rwa [hNum_tensorPow_tensorPow] at h

/-- **Corollary 1.2 (2).**  For `K` with no empty row, `𝒞_H(K) < 𝓜(K)` iff
`𝓜(cl K) < 𝓜(K)`. -/
theorem CH_lt_MM_iff [Nonempty X] (hK : NoEmptyRow K) {S : Finset X}
    (hS : IsRowClutterRep K S) : CH K < MM K ↔ MM (clRel K S) < MM K := by
  rw [(clutter_equivalence hK hS).1]

/-- A size-`k` lower-triangular template in a clutter-reduced `K` (no empty row) gives
`k ≤ 𝒞_H(K)`. -/
theorem natCast_le_CH_of_template [Nonempty X] (hK0 : NoEmptyRow K) (hK : ClutterReduced K)
    {k : ℕ} {r : Fin k → X} {c : Fin k → Y} (hT : IsLowerTriangular K r c) : (k : ℝ) ≤ CH K := by
  have hsm := supermult_hN hK0
  have hcap0 : 0 ≤ CH K := le_trans zero_le_one hsm.one_le_capacity
  refine natCast_le_of_pow_le hcap0 fun M hM => ?_
  have h1 : ((k : ℝ)) ^ M ≤ ((M : ℝ) + 1) ^ k * (hN K M : ℝ) := by
    exact_mod_cast pow_le_mul_hNum hK hT M
  exact h1.trans (mul_le_mul_of_nonneg_left (hsm.le_capacity_pow (by omega)) (by positivity))

/-- `𝒞_H(K) ≤ |X|`. -/
theorem CH_le_card [Nonempty X] (hK0 : NoEmptyRow K) : CH K ≤ Fintype.card X := by
  have hsm := supermult_hN hK0
  refine ciSup_le fun n => ?_
  have h : (hN K (n + 1) : ℝ) ≤ (Fintype.card X : ℝ) ^ (n + 1) := by
    exact_mod_cast hsm.le_pow (n + 1)
  calc root (hN K) (n + 1) ≤ ((Fintype.card X : ℝ) ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) h (by positivity)
    _ = Fintype.card X := Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (Nat.succ_ne_zero n)

/-- Sanity check (non-vacuity): the identity relation on `Fin n` has `𝒞_H = n`. -/
theorem CH_eq_fin (n : ℕ) [NeZero n] : CH (fun x y : Fin n => x = y) = n := by
  have hK0 : NoEmptyRow (fun x y : Fin n => x = y) := fun x => ⟨x, rfl⟩
  have hK : ClutterReduced (fun x y : Fin n => x = y) := fun x x' h => ⟨x, rfl, Ne.symm h⟩
  have hT : IsLowerTriangular (fun x y : Fin n => x = y) id id :=
    ⟨fun _ => rfl, fun i j h => le_of_eq h.symm⟩
  refine le_antisymm ?_ (natCast_le_CH_of_template hK0 hK hT)
  simpa using CH_le_card hK0

end HellyCapacity
