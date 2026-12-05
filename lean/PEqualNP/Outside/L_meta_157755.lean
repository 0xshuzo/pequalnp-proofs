import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157755 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17658602112827782415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩,
      ⟨.and, [2, 3]⟩, ⟨.or, [8, 9]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
