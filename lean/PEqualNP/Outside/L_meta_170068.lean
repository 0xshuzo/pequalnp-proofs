import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170068

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [5]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.or, [4, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_170068

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_170068 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485818470592 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_170068.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_170068.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
