import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_165350 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700868131647471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [0, 8]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 10]⟩], 13⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
