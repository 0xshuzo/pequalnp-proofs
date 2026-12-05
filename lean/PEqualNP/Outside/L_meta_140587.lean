import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140587_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 0]⟩], 9⟩

end PEqualNP.Outside.L_meta_140587_aux

open PEqualNP.Outside.L_meta_140587_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723578340130859690 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
