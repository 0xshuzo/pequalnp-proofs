import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155008

def witness : PEqualNP.CircuitLowerBounds.Circuit where
  gates := [⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [5, 6]⟩,
    ⟨.and, [3, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [8, 10]⟩]
  output := 11

end PEqualNP.Outside.L_meta_155008

theorem PEqualNP.Outside.L_meta_155008 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2521772794968342613 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨L_meta_155008.witness, ?_, by decide, ?_⟩
  · intro g hg
    simp only [L_meta_155008.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
