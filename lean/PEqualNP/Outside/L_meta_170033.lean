import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170033

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.or, [3, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.and, [5, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_170033

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_170033 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723402418270415530 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_170033.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_170033.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
