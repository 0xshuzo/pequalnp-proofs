import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148688_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_148688_aux

open PEqualNP.Outside.L_meta_148688_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148688 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258954268672 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
