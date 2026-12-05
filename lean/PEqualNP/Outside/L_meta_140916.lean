import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140916_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140916_aux

open PEqualNP.Outside.L_meta_140916_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140916 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411518810941030400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
