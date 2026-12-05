import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157903

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [3]⟩,
    ⟨.or, [6, 0]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.or, [8, 1]⟩,
    ⟨.not, [5]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_157903

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_157903 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221708680928428031 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_157903.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_157903.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
