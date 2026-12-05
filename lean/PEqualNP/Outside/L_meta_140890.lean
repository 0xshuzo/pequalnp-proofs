import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140890_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 2]⟩, ⟨.or, [11, 8]⟩], 12⟩

end PEqualNP.Outside.L_meta_140890_aux

open PEqualNP.Outside.L_meta_140890_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140890 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516560093424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
