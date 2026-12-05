import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140819_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140819_aux

open PEqualNP.Outside.L_meta_140819_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140819 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374779942438196480 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
