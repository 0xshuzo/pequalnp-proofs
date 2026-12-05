import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151905 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838263505119477759 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [4, 0]⟩,
                      ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩],
            output := 11 }, ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
