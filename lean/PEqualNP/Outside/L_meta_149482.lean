import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149482_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [1, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149482_aux

open PEqualNP.Outside.L_meta_149482_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149482 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8608443184335770999 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
