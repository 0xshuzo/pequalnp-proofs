import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155155_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_155155_aux

open PEqualNP.Outside.L_meta_155155_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155155 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216923606307503356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
