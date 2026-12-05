import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167914

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 0]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.or, [7, 8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_167914

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_167914 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445331136843021040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_167914.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_167914.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
