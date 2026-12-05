import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151218_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_151218_aux

open PEqualNP.Outside.L_meta_151218_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394639919939532 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
