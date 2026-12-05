import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152280_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152280_aux

open PEqualNP.Outside.L_meta_152280_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152280 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17714158537016694101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
