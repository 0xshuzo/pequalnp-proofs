import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146305

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [3, 6]⟩,
    ⟨.or, [5, 7]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.not, [9]⟩
  ], 10⟩

theorem witness_fanInTwo : FanInTwo witness := by
  simp [FanInTwo, witness]

end PEqualNP.Outside.L_meta_146305

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146305 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (43775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146305.witness, PEqualNP.Outside.L_meta_146305.witness_fanInTwo, by decide, ?_⟩
  decide +kernel
