import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_152343 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375587203016504115 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let C : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [7]⟩,
    ⟨.and, [4, 3]⟩, ⟨.or, [9, 8]⟩], 10⟩
  refine ⟨C, ?_, by decide, ?_⟩
  · intro g hg
    simp only [C, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
