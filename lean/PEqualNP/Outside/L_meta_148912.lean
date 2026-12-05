import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148912

open PEqualNP.CircuitLowerBounds

private def witness : Circuit :=
  ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_148912

theorem PEqualNP.Outside.L_meta_148912 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446730879317373168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨L_meta_148912.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [L_meta_148912.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
