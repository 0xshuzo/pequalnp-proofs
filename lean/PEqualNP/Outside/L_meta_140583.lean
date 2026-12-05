import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140583_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_140583_aux

open PEqualNP.Outside.L_meta_140583_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140583 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17005851681654631424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
