import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151960 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374836017547968511 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [7, 3]⟩,
      ⟨.not, [5]⟩, ⟨.or, [8, 9]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
