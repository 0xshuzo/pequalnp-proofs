import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141051_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_141051_aux

open PEqualNP.Outside.L_meta_141051_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18429010879581323072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
