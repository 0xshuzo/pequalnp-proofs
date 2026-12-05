import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152875_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 1]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_152875_aux

open PEqualNP.Outside.L_meta_152875_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230345896824345363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
