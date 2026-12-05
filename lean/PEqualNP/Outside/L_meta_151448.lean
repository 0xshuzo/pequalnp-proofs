import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151448 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1030792216560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.or, [2, 3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [4, 7]⟩,
                       ⟨.not, [8]⟩, ⟨.and, [6, 9]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
