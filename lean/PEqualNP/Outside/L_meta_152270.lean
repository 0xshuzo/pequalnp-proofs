import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152270_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_152270_aux

open PEqualNP.Outside.L_meta_152270_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8574984534393683712 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
