import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds

theorem PEqualNP.Outside.L_meta_167372 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11940632186630546869 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨({
    gates := [
      ⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [0]⟩, ⟨.not, [7]⟩,
      ⟨.and, [0, 2]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [10, 11]⟩]
    output := 12 } : Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
