import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152096_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_152096_aux

open PEqualNP.Outside.L_meta_152096_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152096 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (64508724495 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
