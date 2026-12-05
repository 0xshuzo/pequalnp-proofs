import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155085_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 6]⟩, ⟨.or, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_155085_aux

open PEqualNP.Outside.L_meta_155085_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155085 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394858828529663 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
