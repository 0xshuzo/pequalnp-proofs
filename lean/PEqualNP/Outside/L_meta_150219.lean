import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150219_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_150219_aux

open PEqualNP.Outside.L_meta_150219_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150219 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771525306237832396 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
