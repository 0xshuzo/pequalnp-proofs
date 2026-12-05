import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156087_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_156087_aux

open PEqualNP.Outside.L_meta_156087_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156087 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15925248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
