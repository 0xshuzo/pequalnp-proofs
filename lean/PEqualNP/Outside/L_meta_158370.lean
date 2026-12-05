import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158370

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 5]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_158370

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_158370 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789168723252565 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_158370.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_158370.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
