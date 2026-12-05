import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152345

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [3, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩,
    ⟨.or, [5, 3]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_152345

theorem PEqualNP.Outside.L_meta_152345 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14636694494052096 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨L_meta_152345.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [L_meta_152345.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
