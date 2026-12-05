import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152063_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_152063_aux

open PEqualNP.Outside.L_meta_152063_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872316009995304960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
