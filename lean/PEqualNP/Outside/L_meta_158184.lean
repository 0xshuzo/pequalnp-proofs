import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158184

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 1]⟩,
    ⟨.and, [6, 5]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158184

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_158184 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608481154137325567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨PEqualNP.Outside.L_meta_158184.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_158184.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
