import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152259_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152259_aux

open PEqualNP.Outside.L_meta_152259_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1433884159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
