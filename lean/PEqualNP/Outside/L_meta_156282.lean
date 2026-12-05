import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156282_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_156282_aux

open PEqualNP.Outside.L_meta_156282_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156282 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17789269212869439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
