import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167408

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [4, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [2, 8]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_167408

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_167408 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1082288143451098965 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_167408.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_167408.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
