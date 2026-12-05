import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_159457 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446466996779290623 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 4]⟩], 13⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
