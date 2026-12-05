import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140600_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [0, 2]⟩, ⟨.or, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140600_aux

open PEqualNP.Outside.L_meta_140600_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140600 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036662136992 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
