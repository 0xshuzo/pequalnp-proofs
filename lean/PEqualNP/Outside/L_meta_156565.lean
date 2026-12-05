import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156565_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [2, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_156565_aux

open PEqualNP.Outside.L_meta_156565_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446639211224006784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
