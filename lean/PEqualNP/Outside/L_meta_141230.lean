import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141230_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [5, 4]⟩, ⟨.and, [5, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_141230_aux

open PEqualNP.Outside.L_meta_141230_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141230 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757451480089545932 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
