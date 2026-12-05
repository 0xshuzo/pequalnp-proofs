import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_170091 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149987760484969984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 0]⟩, ⟨.and, [12, 9]⟩], 13⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
