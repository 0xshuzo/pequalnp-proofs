import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148412_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148412_aux

open PEqualNP.Outside.L_meta_148412_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16204198715730227440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
