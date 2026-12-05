import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168125

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.and, [9, 2]⟩,
    ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_168125

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_168125 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1098825528481140735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨PEqualNP.Outside.L_meta_168125.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_168125.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
