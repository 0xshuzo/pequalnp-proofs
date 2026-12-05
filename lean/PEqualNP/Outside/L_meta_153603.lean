import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153603_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 0]⟩, ⟨.or, [11, 7]⟩, ⟨.or, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_153603_aux

open PEqualNP.Outside.L_meta_153603_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153603 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440809918906428138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
