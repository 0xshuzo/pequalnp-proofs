import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152158_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_152158_aux

open PEqualNP.Outside.L_meta_152158_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16195156190890557440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
