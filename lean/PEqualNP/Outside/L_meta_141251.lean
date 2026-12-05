import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141251_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141251_aux

open PEqualNP.Outside.L_meta_141251_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141251 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864190447615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
