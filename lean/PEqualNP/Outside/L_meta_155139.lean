import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155139_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.not, [5]⟩, ⟨.and, [1, 3]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_155139_aux

open PEqualNP.Outside.L_meta_155139_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155139 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8646761748688229717 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
