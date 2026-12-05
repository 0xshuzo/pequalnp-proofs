import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166882_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.and, [3, 0]⟩,
    ⟨.and, [0, 5]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166882_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_166882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124895497502108160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_166882_aux.witness,
    PEqualNP.Outside.L_meta_166882_aux.witness_fanInTwo, ?_, ?_⟩
  · decide +kernel
  · decide +kernel
