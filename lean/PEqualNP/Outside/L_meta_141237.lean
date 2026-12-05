import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141237_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_141237_aux

open PEqualNP.Outside.L_meta_141237_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141237 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3472328090069250048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
