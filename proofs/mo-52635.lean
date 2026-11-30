import OMAStatements.S_mo_52635

open OMA.S_mo_52635

theorem OMA.solution : type_of% @OMA.S_mo_52635.main := by
  intro n w d hw hd s c e X feasible V
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have hs_succ : ∀ j : Fin n, s j.succ = s j.castSucc + d j := fun j => Fin.partialSum_succ d j
  have he : ‖e‖ = 1 := by simp [e]
  have hns : ∀ a : ℝ, ‖a • e‖ = |a| := by
    intro a
    rw [norm_smul, he, mul_one, Real.norm_eq_abs]
  have hcenter : ∑ i, w i * (s i - c) = 0 := by
    have h1 : ∑ i, w i * (s i - c) = ∑ i, w i * s i - c * ∑ i, w i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [h1]
    have hc : c = (∑ i, w i * s i) / (∑ i, w i) := rfl
    rw [hc, div_mul_cancel₀ _ hW.ne']
    ring
  have hXsub : ∀ i k, X i - X k = (s i - s k) • e := by
    intro i k
    simp only [X]
    rw [← sub_smul]
    congr 1
    ring
  -- chain bound along consecutive indices
  have chain : ∀ Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) →
      ∀ (a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n),
        ‖Y ⟨b, by omega⟩ - Y ⟨a, by omega⟩‖ ≤ s ⟨b, by omega⟩ - s ⟨a, by omega⟩ := by
    intro Y hY a b hab hbn
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      simp
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with h | h
      · subst h
        simp
      · have ih' := ih (by omega) (by omega)
        have hj := hY ⟨b, by omega⟩
        have hs := hs_succ ⟨b, by omega⟩
        have e1 : (⟨b, by omega⟩ : Fin n).succ = ⟨b + 1, by omega⟩ := rfl
        have e2 : (⟨b, by omega⟩ : Fin n).castSucc = ⟨b, by omega⟩ := rfl
        rw [e1, e2] at hj hs
        have tri := norm_sub_le_norm_sub_add_norm_sub (Y ⟨b + 1, by omega⟩) (Y ⟨b, by omega⟩)
          (Y ⟨a, by omega⟩)
        linarith
  have chain2 : ∀ Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ j : Fin n, ‖Y j.succ - Y j.castSucc‖ ≤ d j) →
      ∀ i k : Fin (n + 1), ‖Y i - Y k‖ ≤ |s i - s k| := by
    intro Y hY i k
    rcases le_total i k with hik | hik
    · have := chain Y hY i.val k.val hik (by omega)
      simp only [Fin.eta] at this
      rw [norm_sub_rev]
      calc ‖Y k - Y i‖ ≤ s k - s i := this
        _ ≤ |s k - s i| := le_abs_self _
        _ = |s i - s k| := abs_sub_comm _ _
    · have := chain Y hY k.val i.val hik (by omega)
      simp only [Fin.eta] at this
      exact this.trans (le_abs_self _)
  -- the variance identity for centred configurations
  have hrow : ∀ Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)), ∑ i, w i • Y i = 0 →
      ∀ i, ∑ k, w i * w k * ‖Y i - Y k‖ ^ 2 =
        w i * ‖Y i‖ ^ 2 * (∑ k, w k) + w i * (∑ k, w k * ‖Y k‖ ^ 2) := by
    intro Y hY i
    have h0 : ∑ k, w k * inner ℝ (Y i) (Y k) = 0 := by
      have h1 : ∑ k, w k * inner ℝ (Y i) (Y k) = inner ℝ (Y i) (∑ k, w k • Y k) := by
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [real_inner_smul_right]
      rw [h1, hY, inner_zero_right]
    have h2 : ∀ k, w i * w k * ‖Y i - Y k‖ ^ 2 = w i * ‖Y i‖ ^ 2 * w k +
        w i * (w k * ‖Y k‖ ^ 2) - 2 * w i * (w k * inner ℝ (Y i) (Y k)) := by
      intro k
      rw [norm_sub_sq_real]
      ring
    rw [Finset.sum_congr rfl (fun k _ => h2 k), Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, h0]
    ring
  have ident : ∀ Y : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)), ∑ i, w i • Y i = 0 →
      ∑ i, ∑ k, w i * w k * ‖Y i - Y k‖ ^ 2 = 2 * (∑ i, w i) * (∑ i, w i * ‖Y i‖ ^ 2) := by
    intro Y hY
    rw [Finset.sum_congr rfl (fun i _ => hrow Y hY i), Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul]
    ring
  have hXc : ∑ i, w i • X i = 0 := by
    simp only [X]
    have : ∑ i, w i • ((s i - c) • e) = (∑ i, w i * (s i - c)) • e := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]
    rw [this, hcenter, zero_smul]
  have hXd : ∀ j : Fin n, ‖X j.succ - X j.castSucc‖ ≤ d j := by
    intro j
    rw [hXsub, hns, hs_succ j]
    rw [show s j.castSucc + d j - s j.castSucc = d j by ring, abs_of_nonneg (hd j)]
  have hVX : V X = ∑ i, w i * (s i - c) ^ 2 := by
    simp only [V]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [X]
    rw [hns, sq_abs]
  refine ⟨⟨hXd, hXc⟩, hVX, ?_⟩
  rintro Y ⟨hYd, hYc⟩
  have key : ∑ i, ∑ k, w i * w k * ‖Y i - Y k‖ ^ 2 ≤ ∑ i, ∑ k, w i * w k * ‖X i - X k‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro k _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i).le (hw k).le)
    rw [hXsub, hns]
    exact pow_le_pow_left₀ (norm_nonneg _) (chain2 Y hYd i k) 2
  rw [ident Y hYc, ident X hXc] at key
  have h2W : 0 < 2 * ∑ i, w i := by linarith
  exact le_of_mul_le_mul_left key h2W
