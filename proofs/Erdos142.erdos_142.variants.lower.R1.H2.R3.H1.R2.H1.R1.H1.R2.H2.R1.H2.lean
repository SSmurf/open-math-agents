import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R2.H1.R1.H1.R2.H2.R1
-- Credit: @SSmurf

namespace OMA.SS46

open Filter Real

theorem r_card_le {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ Erdos142.r k N := by
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, _, rfl⟩
    exact (Finset.card_mono hU).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩

theorem r_mono (k : ℕ) : Monotone (Erdos142.r k) := by
  intro M N hMN
  unfold Erdos142.r
  apply csSup_le'
  rintro _ ⟨S, hS, hfree, rfl⟩
  exact r_card_le (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

theorem transfer_aux (f : ℕ → ℕ) (hf : Monotone f) (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε)
    (h : ∀ᶠ j : ℕ in atTop, (f (2 ^ j) : ℝ) ≤ (2 : ℝ) ^ j * exp (-c * (j : ℝ) ^ ε)) :
    ∀ᶠ N : ℕ in atTop, (f N : ℝ) ≤ 2 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp h
  refine Filter.eventually_atTop.mpr ⟨2 ^ J + 1, fun N hN => ?_⟩
  have hJpos : 0 < 2 ^ J := Nat.two_pow_pos J
  have hN0 : N ≠ 0 := by omega
  set j := Nat.log 2 N + 1 with hj
  have hlt : N < 2 ^ j := Nat.lt_pow_succ_log_self (by norm_num) N
  have hle : 2 ^ (j - 1) ≤ N := by
    rw [hj, Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 hN0
  have hJj : J ≤ j := by
    by_contra hcon
    push Not at hcon
    have : 2 ^ j ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hcon.le
    omega
  have hbound := hJ j hJj
  have hmono : (f N : ℝ) ≤ (f (2 ^ j) : ℝ) := by exact_mod_cast hf hlt.le
  have h2j : (2 : ℝ) ^ j ≤ 2 * (N : ℝ) := by
    have : 2 ^ j ≤ 2 * N := by
      have hj1 : j = (j - 1) + 1 := by omega
      have hp : 2 ^ j = 2 ^ (j - 1) * 2 := by rw [← pow_succ, ← hj1]
      rw [hp]; omega
    exact_mod_cast this
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN0
  have hlog0 : 0 ≤ log (N : ℝ) := Real.log_nonneg hNpos
  have hlogj : log (N : ℝ) ≤ (j : ℝ) := by
    have h1 : log (N : ℝ) ≤ log ((2 : ℝ) ^ j) := by
      apply Real.log_le_log (by linarith)
      exact_mod_cast hlt.le
    rw [Real.log_pow] at h1
    have h2 : log (2 : ℝ) ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := by positivity
    nlinarith
  have hpow : log (N : ℝ) ^ ε ≤ (j : ℝ) ^ ε := Real.rpow_le_rpow hlog0 hlogj hε.le
  have hexp : exp (-c * (j : ℝ) ^ ε) ≤ exp (-c * log (N : ℝ) ^ ε) := by
    apply Real.exp_le_exp.mpr; nlinarith
  calc (f N : ℝ) ≤ (f (2 ^ j) : ℝ) := hmono
    _ ≤ (2 : ℝ) ^ j * exp (-c * (j : ℝ) ^ ε) := by exact_mod_cast hbound
    _ ≤ 2 * (N : ℝ) * exp (-c * (j : ℝ) ^ ε) := by
        apply mul_le_mul_of_nonneg_right h2j (Real.exp_pos _).le
    _ ≤ 2 * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
        apply mul_le_mul_of_nonneg_left hexp; positivity

end OMA.SS46

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro k c ε hc hε h
  exact OMA.SS46.transfer_aux (Erdos142.r k) (OMA.SS46.r_mono k) c ε hc hε h
