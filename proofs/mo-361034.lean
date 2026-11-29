import OMAStatements.S_mo_361034
import Mathlib

namespace OMA.S_mo_361034.Proof

open MeasureTheory ProbabilityTheory

variable {Ω : Type}

/-- `η n = ∑_{i < n} (ξ i)²`. -/
def eta (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ Finset.range n, ξ i ω ^ 2

/-- The process of the question. -/
noncomputable def zeta (ξ : ℕ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  eta ξ ⌊t⌋₊ ω * (t - ⌊t⌋₊) * (eta ξ (⌊t⌋₊ + 1) ω * (⌊t⌋₊ + 1 - t))

lemma zeta_two (ξ : ℕ → Ω → ℝ) : zeta ξ 2 = fun _ => 0 := by
  funext ω
  simp [zeta]

lemma zeta_three_half (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    zeta ξ (3 / 2) ω = ξ 0 ω ^ 2 * (ξ 0 ω ^ 2 + ξ 1 ω ^ 2) / 4 := by
  have hf : ⌊(3 / 2 : ℝ)⌋₊ = 1 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  simp only [zeta, hf, eta, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

lemma zeta_five_half (ξ : ℕ → Ω → ℝ) (ω : Ω) :
    zeta ξ (5 / 2) ω =
      (ξ 0 ω ^ 2 + ξ 1 ω ^ 2) * (ξ 0 ω ^ 2 + ξ 1 ω ^ 2 + ξ 2 ω ^ 2) / 4 := by
  have hf : ⌊(5 / 2 : ℝ)⌋₊ = 2 := (Nat.floor_eq_iff (by norm_num)).2 ⟨by norm_num, by norm_num⟩
  simp only [zeta, hf, eta, Finset.sum_range_succ, Finset.sum_range_zero]
  push_cast
  ring

lemma measurable_zeta [MeasurableSpace Ω] (ξ : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (ξ n))
    (t : ℝ) : Measurable (zeta ξ t) := by
  have he : ∀ n, Measurable (eta ξ n) := fun n =>
    Finset.measurable_sum _ (fun i _ => (hmeas i).pow_const 2)
  exact ((he _).mul_const _).mul ((he _).mul_const _)

lemma pos_of [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (p : ℝ → ℝ)
    (hmap : P.map X = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (hp : Measurable p) (hpos : ∀ x, 0 < p x) (hX : Measurable X) (S : Set ℝ)
    (hS : MeasurableSet S) (hvol : volume S ≠ 0) : P (X ⁻¹' S) ≠ 0 := by
  rw [← Measure.map_apply hX hS, hmap]
  intro h0
  rw [withDensity_apply_eq_zero' hp.ennreal_ofReal.aemeasurable] at h0
  have : {x | ENNReal.ofReal (p x) ≠ 0} = Set.univ := by
    ext x; simp [hpos x]
  rw [this, Set.univ_inter] at h0
  exact hvol h0

lemma aux (F : MeasurableSpace Ω) [m0 : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (hFle : F ≤ m0) (E B : Set Ω) (hEm : MeasurableSet E)
    (hBF : MeasurableSet[F] B) (hdisj : E ∩ B = ∅) (hBpos : P B ≠ 0) (hEpos : P E ≠ 0)
    (H : P[E.indicator (1 : Ω → ℝ) | F] =ᵐ[P] fun _ => ∫ x, E.indicator (1 : Ω → ℝ) x ∂P) :
    False := by
  have hint : Integrable (E.indicator (1 : Ω → ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hEm
  have h1 : ∫ ω in B, (P[E.indicator (1 : Ω → ℝ) | F]) ω ∂P = ∫ ω in B, E.indicator (1 : Ω → ℝ) ω ∂P :=
    setIntegral_condExp hFle hint hBF
  have h2 : ∫ ω in B, E.indicator (1 : Ω → ℝ) ω ∂P = 0 := by
    rw [integral_indicator hEm, Measure.restrict_restrict hEm, hdisj]
    simp
  have h3 : ∫ ω in B, (P[E.indicator (1 : Ω → ℝ) | F]) ω ∂P
      = ∫ ω in B, (∫ x, E.indicator (1 : Ω → ℝ) x ∂P) ∂P :=
    integral_congr_ae (ae_restrict_of_ae H)
  rw [h1, h2, setIntegral_const, integral_indicator_one hEm] at h3
  have hB' : P.real B ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hBpos, measure_ne_top _ _⟩
  have hE' : P.real E ≠ 0 := by
    rw [measureReal_def, ENNReal.toReal_ne_zero]; exact ⟨hEpos, measure_ne_top _ _⟩
  exact mul_ne_zero hB' hE' (by simpa using h3.symm)

lemma core [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ → Ω → ℝ) (p : ℝ → ℝ) (hmeas : ∀ n, Measurable (ξ n)) (hind : iIndepFun ξ P)
    (hp : Measurable p) (hpos : ∀ x, 0 < p x)
    (hmap : ∀ n, P.map (ξ n) = volume.withDensity (fun x => ENNReal.ofReal (p x)))
    (H : P[(zeta ξ (5 / 2) ⁻¹' Set.Iic 1).indicator (1 : Ω → ℝ) |
          ⨆ r ∈ Set.Icc (0 : ℝ) 2, MeasurableSpace.comap (zeta ξ r) inferInstance]
        =ᵐ[P] P[(zeta ξ (5 / 2) ⁻¹' Set.Iic 1).indicator (1 : Ω → ℝ) |
          MeasurableSpace.comap (zeta ξ 2) inferInstance]) : False := by
  set E : Set Ω := zeta ξ (5 / 2) ⁻¹' Set.Iic 1 with hE
  set B : Set Ω := zeta ξ (3 / 2) ⁻¹' Set.Ioi 1 with hB
  have hEm : MeasurableSet E := measurable_zeta ξ hmeas _ measurableSet_Iic
  have hFle : (⨆ r ∈ Set.Icc (0 : ℝ) 2, MeasurableSpace.comap (zeta ξ r) inferInstance)
      ≤ ‹MeasurableSpace Ω› :=
    iSup₂_le fun r _ => (measurable_zeta ξ hmeas r).comap_le
  have hBF : MeasurableSet[⨆ r ∈ Set.Icc (0 : ℝ) 2,
      MeasurableSpace.comap (zeta ξ r) inferInstance] B := by
    have hle : MeasurableSpace.comap (zeta ξ (3 / 2)) inferInstance ≤
        ⨆ r ∈ Set.Icc (0 : ℝ) 2, MeasurableSpace.comap (zeta ξ r) inferInstance :=
      le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Set.Icc (0 : ℝ) 2) =>
        MeasurableSpace.comap (zeta ξ r) inferInstance) (3 / 2) ⟨by norm_num, by norm_num⟩
    exact hle B ⟨Set.Ioi 1, measurableSet_Ioi, rfl⟩
  -- the two events are disjoint
  have hdisj : E ∩ B = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    have h1' : zeta ξ (5 / 2) ω ≤ 1 := h1
    have h2' : 1 < zeta ξ (3 / 2) ω := h2
    rw [zeta_five_half] at h1'
    rw [zeta_three_half] at h2'
    nlinarith [sq_nonneg (ξ 0 ω), sq_nonneg (ξ 1 ω), sq_nonneg (ξ 2 ω),
      mul_nonneg (add_nonneg (sq_nonneg (ξ 0 ω)) (sq_nonneg (ξ 1 ω)))
        (add_nonneg (sq_nonneg (ξ 1 ω)) (sq_nonneg (ξ 2 ω)))]
  -- both have positive probability
  have hBpos : P B ≠ 0 := by
    have h0 := pos_of P (ξ 0) p (hmap 0) hp hpos (hmeas 0) (Set.Ioi 2) measurableSet_Ioi
      (by simp)
    have hsub : ξ 0 ⁻¹' Set.Ioi 2 ⊆ B := by
      intro ω hω
      have h2 : (2 : ℝ) < ξ 0 ω := hω
      show 1 < zeta ξ (3 / 2) ω
      rw [zeta_three_half]
      nlinarith [sq_nonneg (ξ 1 ω), mul_pos (show (0:ℝ) < ξ 0 ω by linarith) (show (0:ℝ) < ξ 0 ω by linarith),
        mul_nonneg (sq_nonneg (ξ 0 ω)) (sq_nonneg (ξ 1 ω)), sq_nonneg (ξ 0 ω ^ 2 - 4)]
    exact fun h => h0 (measure_mono_null hsub h)
  have hEpos : P E ≠ 0 := by
    have hprod := hind.meas_biInter (S := Finset.range 3)
      (s := fun i => ξ i ⁻¹' Set.Icc (-(1 / 2)) (1 / 2))
      (fun i _ => ⟨Set.Icc (-(1 / 2)) (1 / 2), measurableSet_Icc, rfl⟩)
    have h0 : (∏ i ∈ Finset.range 3, P (ξ i ⁻¹' Set.Icc (-(1 / 2)) (1 / 2))) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro i _
      exact pos_of P (ξ i) p (hmap i) hp hpos (hmeas i) _ measurableSet_Icc (by simp)
    have hsub : (⋂ i ∈ Finset.range 3, ξ i ⁻¹' Set.Icc (-(1 / 2) : ℝ) (1 / 2)) ⊆ E := by
      intro ω hω
      simp only [Set.mem_iInter, Finset.mem_range, Set.mem_preimage, Set.mem_Icc] at hω
      have a0 := hω 0 (by norm_num)
      have a1 := hω 1 (by norm_num)
      have a2 := hω 2 (by norm_num)
      show zeta ξ (5 / 2) ω ≤ 1
      rw [zeta_five_half]
      have b0 : ξ 0 ω ^ 2 ≤ 1 / 4 := by nlinarith
      have b1 : ξ 1 ω ^ 2 ≤ 1 / 4 := by nlinarith
      have b2 : ξ 2 ω ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith [sq_nonneg (ξ 0 ω), sq_nonneg (ξ 1 ω), sq_nonneg (ξ 2 ω),
        mul_le_mul (add_le_add b0 b1) (add_le_add (add_le_add b0 b1) b2)
          (add_nonneg (add_nonneg (sq_nonneg (ξ 0 ω)) (sq_nonneg (ξ 1 ω))) (sq_nonneg (ξ 2 ω)))
          (by norm_num : (0:ℝ) ≤ 1 / 4 + 1 / 4)]
    rw [← hprod] at h0
    exact fun h => h0 (measure_mono_null hsub h)
  -- the right side is the constant `P E`
  have hbot : MeasurableSpace.comap (zeta ξ 2) inferInstance = ⊥ := by
    rw [zeta_two]; exact MeasurableSpace.comap_const 0
  rw [hbot, condExp_bot] at H
  exact aux _ P hFle E B hEm hBF hdisj hBpos hEpos H

end OMA.S_mo_361034.Proof

open MeasureTheory ProbabilityTheory OMA.S_mo_361034.Proof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361034.main) := by
  intro h
  obtain ⟨Ω, mΩ, P, ξ, hmeas, hlaw, hind, hP⟩ := exists_iid ℕ (gaussianReal 0 1)
  have hmap : ∀ n, P.map (ξ n)
      = volume.withDensity (fun x => ENNReal.ofReal (gaussianPDFReal 0 1 x)) := by
    intro n
    rw [(hlaw n).map_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero]
    rfl
  have hpos : ∀ x, 0 < gaussianPDFReal 0 1 x := fun x => gaussianPDFReal_pos 0 1 x one_ne_zero
  have hpm := measurable_gaussianPDFReal 0 1
  exact core P ξ _ hmeas hind hpm hpos hmap
    (h Ω P ξ _ hmeas hind hpm hpos hmap 2 (5 / 2) (by norm_num) (by norm_num) (Set.Iic 1)
      measurableSet_Iic)
