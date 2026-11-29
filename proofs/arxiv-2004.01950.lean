import OMAStatements.S_arxiv_2004_01950

open OMA.S_arxiv_2004_01950

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_01950.main := by
  intro G X _ _ _ _
  dsimp only
  have hS : ∀ (g : G) (x : X), g • x = x → g ∈ fixedPointGenerators G X :=
    fun g x h => Subgroup.subset_closure ⟨x, h⟩
  refine ⟨⟨fun n hn g => ?_⟩, fun x => ?_, fun g x => ?_⟩
  · unfold fixedPointGenerators at hn
    induction hn using Subgroup.closure_induction generalizing g with
    | mem y hy =>
      obtain ⟨x, hx⟩ := hy
      apply hS _ (g • x)
      rw [mul_smul, mul_smul, inv_smul_smul, hx]
    | one => simp [Subgroup.one_mem]
    | mul a b _ _ iha ihb =>
      have : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
      rw [this]; exact Subgroup.mul_mem _ (iha g) (ihb g)
    | inv a _ iha =>
      have : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
      rw [this]; exact Subgroup.inv_mem _ (iha g)
  · rw [← MulAction.index_stabilizer]
    apply Subgroup.index_antitone
    intro g hg
    exact hS g x (MulAction.mem_stabilizer_iff.1 hg)
  · constructor
    · intro h
      obtain ⟨r, hr⟩ := MulAction.mem_orbit_iff.1 h
      have hr' : (r : G) • x = g • x := hr
      have h1 : ((r : G)⁻¹ * g) • x = x := by
        rw [mul_smul, ← hr', inv_smul_smul]
      have h2 := hS _ x h1
      have h3 : g = (r : G) * ((r : G)⁻¹ * g) := by group
      rw [h3]
      exact Subgroup.mul_mem _ r.2 h2
    · intro hg
      exact MulAction.mem_orbit_iff.2 ⟨⟨g, hg⟩, rfl⟩
