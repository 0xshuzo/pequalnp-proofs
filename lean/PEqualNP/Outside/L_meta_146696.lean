import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146696

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.or, [2, 7]⟩,
    ⟨.and, [0, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 3]⟩
  ], 11⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146696

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146696 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124997749231344896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146696.witness, PEqualNP.Outside.L_meta_146696.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
