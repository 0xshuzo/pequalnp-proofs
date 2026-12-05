import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155742

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.and, [2, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_155742

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_155742 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (105548821299200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨PEqualNP.Outside.L_meta_155742.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_155742.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
