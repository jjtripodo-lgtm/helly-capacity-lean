module
public import Mathlib.Analysis.Subadditive
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
@[expose] public section




open Filter Topology Set

noncomputable section

namespace HellyCapacity

/-- `u_N^{1/N}` as a real number. -/
def root (u : ℕ → ℕ) (n : ℕ) : ℝ := (u n : ℝ) ^ ((n : ℝ)⁻¹)

/-- The capacity `sup_{N ≥ 1} u_N^{1/N}`. -/
def capacity (u : ℕ → ℕ) : ℝ := ⨆ n : ℕ, root u (n + 1)

/-- Hypotheses of Lemma 0.1 (1): `1 ≤ u_N ≤ B^N` and `u_a u_b ≤ u_{a+b}`. -/
structure Supermult (u : ℕ → ℕ) (B : ℕ) : Prop where
  one_le : ∀ n, 1 ≤ u n
  mul_le : ∀ a b, u a * u b ≤ u (a + b)
  le_pow : ∀ n, u n ≤ B ^ n

namespace Supermult

variable {u : ℕ → ℕ} {B : ℕ}

theorem pos (hu : Supermult u B) (n : ℕ) : (0 : ℝ) < u n := by
  have := hu.one_le n
  exact_mod_cast this

/-- Fekete: the limit exists, equals the capacity, and dominates every term. -/
theorem tendsto_and_le (hu : Supermult u B) :
    Tendsto (root u) atTop (𝓝 (capacity u)) ∧ ∀ n, n ≠ 0 → root u n ≤ capacity u := by
  let v : ℕ → ℝ := fun n => -Real.log (u n)
  have hv : Subadditive v := fun a b => by
    simp only [v]
    have h1 : ((u a : ℝ) * u b) ≤ u (a + b) := by exact_mod_cast hu.mul_le a b
    have h2 := Real.log_le_log (mul_pos (hu.pos a) (hu.pos b)) h1
    rw [Real.log_mul (hu.pos a).ne' (hu.pos b).ne'] at h2
    linarith
  have hB1 : (1 : ℝ) ≤ B := by
    have := (hu.one_le 1).trans (hu.le_pow 1)
    rw [pow_one] at this
    exact_mod_cast this
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hbdd : BddBelow (range fun n => v n / n) := by
    refine ⟨-Real.log B, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp; linarith
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [le_div_iff₀ hn']
      have h1 : (u n : ℝ) ≤ (B : ℝ) ^ n := by exact_mod_cast hu.le_pow n
      have h2 := Real.log_le_log (hu.pos n) h1
      rw [Real.log_pow] at h2
      simp only [v]
      linarith
  have ht := hv.tendsto_lim hbdd
  have hkey : ∀ n, root u n = Real.exp (-(v n / n)) := fun n => by
    simp only [root, v, Real.rpow_def_of_pos (hu.pos n), div_eq_mul_inv, neg_mul, neg_neg]
  have htend : Tendsto (root u) atTop (𝓝 (Real.exp (-hv.lim))) := by
    have := (Real.continuous_exp.tendsto _).comp ht.neg
    refine this.congr fun n => ?_
    simp [hkey n]
  have hle : ∀ n, n ≠ 0 → root u n ≤ Real.exp (-hv.lim) := fun n hn => by
    rw [hkey n]
    exact Real.exp_le_exp.2 (neg_le_neg (hv.lim_le_div hbdd hn))
  have hbddA : BddAbove (range fun n => root u (n + 1)) := by
    refine ⟨Real.exp (-hv.lim), ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hle (n + 1) (Nat.succ_ne_zero n)
  have hcap_le : ∀ n, n ≠ 0 → root u n ≤ capacity u := fun n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact le_ciSup hbddA m
  have hcap : capacity u = Real.exp (-hv.lim) := by
    refine le_antisymm (ciSup_le fun n => hle (n + 1) (Nat.succ_ne_zero n)) ?_
    refine le_of_tendsto htend (eventually_atTop.2 ⟨1, fun n hn => hcap_le n ?_⟩)
    omega
  rw [hcap] at hcap_le ⊢
  exact ⟨htend, hcap_le⟩

/-- **Lemma 0.1 (1)** (Fekete): `u_N^{1/N} → capacity u`. -/
theorem tendsto (hu : Supermult u B) : Tendsto (root u) atTop (𝓝 (capacity u)) :=
  hu.tendsto_and_le.1

theorem root_le (hu : Supermult u B) {n : ℕ} (hn : n ≠ 0) : root u n ≤ capacity u :=
  hu.tendsto_and_le.2 n hn

theorem le_capacity_pow (hu : Supermult u B) {n : ℕ} (hn : n ≠ 0) :
    (u n : ℝ) ≤ capacity u ^ n := by
  have h := hu.root_le hn
  have h0 : 0 ≤ root u n := Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (u n : ℝ) = root u n ^ n := (Real.rpow_inv_natCast_pow (Nat.cast_nonneg _) hn).symm
    _ ≤ capacity u ^ n := pow_le_pow_left₀ h0 h n

theorem one_le_capacity (hu : Supermult u B) : 1 ≤ capacity u := by
  have h := hu.root_le (n := 1) one_ne_zero
  have h1 : (1 : ℝ) ≤ u 1 := by exact_mod_cast hu.one_le 1
  have hr : root u 1 = u 1 := by simp [root]
  rw [hr] at h
  exact h1.trans h

end Supermult

/-- Monotonicity of capacities under pointwise domination. -/
theorem capacity_mono {u w : ℕ → ℕ} {B : ℕ} (hw : Supermult w B) (h : ∀ n, u n ≤ w n) :
    capacity u ≤ capacity w := by
  have hbddA : BddAbove (range fun n => root w (n + 1)) :=
    ⟨capacity w, by rintro _ ⟨n, rfl⟩; exact hw.root_le (Nat.succ_ne_zero n)⟩
  refine ciSup_mono hbddA fun n => ?_
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h (n + 1)) (by positivity)

end HellyCapacity
