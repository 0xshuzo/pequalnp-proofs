import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155614_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [5, 2]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155614_aux

open PEqualNP.Outside.L_meta_155614_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155614 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3377751512780559 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
