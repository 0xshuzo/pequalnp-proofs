import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167619

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [5, 1]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_167619

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_167619 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (150409754705920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167619.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_167619.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
