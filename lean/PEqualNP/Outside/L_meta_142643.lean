import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142643_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_142643_aux

open PEqualNP.Outside.L_meta_142643_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142643 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468025737162571968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
