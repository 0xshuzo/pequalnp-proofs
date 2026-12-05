import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148578_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [4]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_148578_aux

open PEqualNP.Outside.L_meta_148578_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13835269986148417536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
