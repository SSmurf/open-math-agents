import OMAStatements.S_mo_179576
import Mathlib

open OMA.S_mo_179576 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_179576.main) := by
  intro h
  have hp : IsPeriodicPoint Unit (X := Unit) () := by
    unfold IsPeriodicPoint; infer_instance
  obtain ⟨g, hg, -⟩ := h Unit Unit () hp Set.univ Filter.univ_mem Set.univ isCompact_univ
  exact hg (Set.mem_univ g)
