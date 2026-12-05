import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_166056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297697810444858112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [0, 4]⟩, ⟨.not, [4]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 6]⟩], 13⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
