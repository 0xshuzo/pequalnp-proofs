import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146440

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 7]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.and, [5, 9]⟩,
    ⟨.or, [8, 10]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146440

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146440 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239693347684352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146440.witness, PEqualNP.Outside.L_meta_146440.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
