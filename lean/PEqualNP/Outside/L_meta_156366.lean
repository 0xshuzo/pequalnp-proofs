import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156366

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [0, 4]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.and, [8, 2]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156366

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_156366 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11574344868597618005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_156366.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_156366.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
