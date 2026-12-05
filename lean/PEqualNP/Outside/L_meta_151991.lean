import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151991_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨.or, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

lemma witness_fanInTwo : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151991_aux

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem PEqualNP.Outside.L_meta_151991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222124651708415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_151991_aux.witness,
    PEqualNP.Outside.L_meta_151991_aux.witness_fanInTwo, ?_, ?_⟩
  · decide +kernel
  · decide +kernel

