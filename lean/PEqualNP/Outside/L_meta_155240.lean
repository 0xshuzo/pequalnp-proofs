import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155240_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [4]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_155240_aux

open PEqualNP.Outside.L_meta_155240_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155240 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073355853823 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
