import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154891 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073655873728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [2, 3]⟩,
      ⟨.and, [1, 4]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [7, 10]⟩], output := 11 },
    ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · intro x
    revert x
    decide +kernel
