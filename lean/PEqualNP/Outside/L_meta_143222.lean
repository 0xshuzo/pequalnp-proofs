import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143222_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_143222_aux

open PEqualNP.Outside.L_meta_143222_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143222 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1374723782279954431 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
