import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168914

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [5, 3]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_168914

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_168914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102579686247436 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_168914.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_168914.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
