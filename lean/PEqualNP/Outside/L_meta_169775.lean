import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169775

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [0, 4]⟩,
    ⟨.or, [1, 5]⟩,
    ⟨.and, [3, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_169775

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_169775 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398893327371267788 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_169775.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_169775.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
