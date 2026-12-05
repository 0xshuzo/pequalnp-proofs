import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143782_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_143782_aux

open PEqualNP.Outside.L_meta_143782_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143782 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072266711040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
