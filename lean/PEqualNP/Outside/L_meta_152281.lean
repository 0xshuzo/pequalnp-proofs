import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152281_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152281_aux

open PEqualNP.Outside.L_meta_152281_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152281 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12884902659 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
