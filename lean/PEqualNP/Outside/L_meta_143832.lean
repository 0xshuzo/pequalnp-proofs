import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143832_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [7, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_143832_aux

open PEqualNP.Outside.L_meta_143832_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143832 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073187418336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
