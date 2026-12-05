import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150115_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150115_aux

open PEqualNP.Outside.L_meta_150115_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150115 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814741927731 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
