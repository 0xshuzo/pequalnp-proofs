import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141238_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_141238_aux

open PEqualNP.Outside.L_meta_141238_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681795584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
