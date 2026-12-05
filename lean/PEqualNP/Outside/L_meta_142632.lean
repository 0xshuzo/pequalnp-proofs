import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142632_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [6, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_142632_aux

open PEqualNP.Outside.L_meta_142632_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142632 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072853900543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
