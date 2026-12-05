import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156611_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 2]⟩, ⟨.or, [4, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_156611_aux

open PEqualNP.Outside.L_meta_156611_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156611 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12294829184607322624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
