import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150889_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_150889_aux

open PEqualNP.Outside.L_meta_150889_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150889 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641735638159633 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
