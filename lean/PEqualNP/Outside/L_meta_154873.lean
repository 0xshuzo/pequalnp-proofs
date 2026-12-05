import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_154873 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249940522881296896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨({ gates := [⟨.or, [1, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 5]⟩,
                        ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 3]⟩],
             output := 11 } : Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
