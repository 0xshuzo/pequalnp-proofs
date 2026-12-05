import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140677_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [8]⟩], 9⟩

end PEqualNP.Outside.L_meta_140677_aux

open PEqualNP.Outside.L_meta_140677_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140677 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1107708895240871775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
