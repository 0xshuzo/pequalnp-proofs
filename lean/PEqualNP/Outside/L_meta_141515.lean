import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141515_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_141515_aux

open PEqualNP.Outside.L_meta_141515_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141515 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17149931685391944704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
