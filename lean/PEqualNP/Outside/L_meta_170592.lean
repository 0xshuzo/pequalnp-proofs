import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_170592 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348815314572629 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [5, 0]⟩, ⟨.and, [5, 1]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [12, 11]⟩], 13⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
