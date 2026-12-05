import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155720_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [5, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155720_aux

open PEqualNP.Outside.L_meta_155720_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155720 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9799982325021837320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
