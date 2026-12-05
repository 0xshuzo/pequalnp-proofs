import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152291_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.or, [0, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_152291_aux

open PEqualNP.Outside.L_meta_152291_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152291 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1157690018085531648 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
