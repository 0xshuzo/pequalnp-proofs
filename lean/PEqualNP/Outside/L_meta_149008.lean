import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149008_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_149008_aux

open PEqualNP.Outside.L_meta_149008_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149008 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914690057506575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
