import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155145_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_155145_aux

open PEqualNP.Outside.L_meta_155145_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155145 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073687199402 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
