import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149143_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_149143_aux

open PEqualNP.Outside.L_meta_149143_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149143 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17564318926299528960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
