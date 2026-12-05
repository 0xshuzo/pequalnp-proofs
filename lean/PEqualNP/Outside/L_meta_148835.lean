import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148835

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [3, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.not, [7]⟩,
    ⟨.or, [2, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148835

theorem PEqualNP.Outside.L_meta_148835 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14773439574101525765 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_148835.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [L_meta_148835.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
