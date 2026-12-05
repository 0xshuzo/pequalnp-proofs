import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141900_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_141900_aux

open PEqualNP.Outside.L_meta_141900_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18158790778514632704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
