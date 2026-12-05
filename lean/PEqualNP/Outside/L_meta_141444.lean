import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141444_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 0]⟩, ⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.not, [7]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_141444_aux

open PEqualNP.Outside.L_meta_141444_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141444 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8825501086245354106 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
