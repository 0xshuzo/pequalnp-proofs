import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152309 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249983400982613760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨{ gates := [⟨.and, [0, 5]⟩, ⟨.or, [4, 2]⟩, ⟨.not, [7]⟩,
                      ⟨.or, [6, 8]⟩, ⟨.and, [9, 3]⟩], output := 10 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
