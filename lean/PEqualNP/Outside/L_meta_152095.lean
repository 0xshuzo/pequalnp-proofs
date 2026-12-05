import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152095_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_152095_aux

open PEqualNP.Outside.L_meta_152095_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152095 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18375811297028862723 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
