import OMAStatements.S_mo_239355

theorem OMA.solution : type_of% @OMA.S_mo_239355.main := by
  refine ⟨?_, ?_⟩
  · intro X R hR
    obtain ⟨i, hi⟩ : ∃ i, (R i).card = sInf (Set.range fun n => (R n).card) :=
      Nat.sInf_mem (Set.range_nonempty _)
    refine ⟨i, fun j hj => ?_⟩
    apply Finset.eq_of_subset_of_card_le (hR hj)
    rw [hi]
    exact Nat.sInf_le ⟨j, rfl⟩
  · intro k
    classical
    refine ⟨fun n => if n ≤ k then Finset.univ
      else Finset.univ.filter (fun p : Fin 2 × Fin 2 => p.1 = p.2), ?_, ?_, ?_, ?_⟩
    · intro a b hab
      dsimp only
      split_ifs <;> first | exact le_rfl | exact Finset.filter_subset _ _ | (exfalso; omega)
    · intro n
      by_cases h : n ≤ k
      · simp only [h, if_true]
        exact ⟨fun _ => Finset.mem_univ _, fun _ => Finset.mem_univ _, fun _ _ => Finset.mem_univ _⟩
      · simp only [h, if_false]
        refine ⟨fun x => by simp, fun {x y} hxy => by simp_all, fun {x y z} h1 h2 => by simp_all⟩
    · intro j hj
      simp [hj]
    · have hk : ¬ (k + 1 ≤ k) := by omega
      simp only [hk, if_false]
      intro h
      have h0 := Finset.mem_univ ((0 : Fin 2), (1 : Fin 2))
      rw [← h] at h0
      simp at h0
