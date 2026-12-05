import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141917_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_141917_aux

open PEqualNP.Outside.L_meta_141917_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141917 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072846101504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
