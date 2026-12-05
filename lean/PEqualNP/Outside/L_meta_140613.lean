import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140613_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 2]⟩], 9⟩

end PEqualNP.Outside.L_meta_140613_aux

open PEqualNP.Outside.L_meta_140613_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361552489416007680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
