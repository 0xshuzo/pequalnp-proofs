import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162016

private def circuit : PEqualNP.CircuitLowerBounds.Circuit :=
  ⟨[⟨.not, [0]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [7, 2]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_162016

set_option maxRecDepth 10000 in
theorem PEqualNP.Outside.L_meta_162016 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442521193144647680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨PEqualNP.Outside.L_meta_162016.circuit, ?_, by decide +kernel, by decide +kernel⟩
  intro g hg
  simp only [PEqualNP.Outside.L_meta_162016.circuit, List.mem_cons, List.not_mem_nil,
    or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
