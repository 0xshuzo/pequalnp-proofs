import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143590_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_143590_aux

open PEqualNP.Outside.L_meta_143590_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143590 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069987250995 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
