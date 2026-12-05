import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140891_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_140891_aux

open PEqualNP.Outside.L_meta_140891_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140891 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414629295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
