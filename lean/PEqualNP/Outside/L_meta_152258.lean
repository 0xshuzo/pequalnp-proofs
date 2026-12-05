import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152258_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_152258_aux

open PEqualNP.Outside.L_meta_152258_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152258 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2139029504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
