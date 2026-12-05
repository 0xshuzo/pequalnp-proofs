import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154782_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [10, 11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154782_aux

open PEqualNP.Outside.L_meta_154782_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8589339976111698739 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
