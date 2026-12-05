import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156583_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_156583_aux

open PEqualNP.Outside.L_meta_156583_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10304393177838128896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
