import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155032_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_155032_aux

open PEqualNP.Outside.L_meta_155032_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155032 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13895224246387671125 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
