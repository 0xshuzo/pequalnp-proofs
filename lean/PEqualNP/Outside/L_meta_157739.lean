import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_157739 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608480570020790256 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.and, [1, 5]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [5, 7]⟩,
                        ⟨.and, [0, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩],
            output := 11 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
