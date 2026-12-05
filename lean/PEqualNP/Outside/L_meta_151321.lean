import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151321_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_151321_aux

open PEqualNP.Outside.L_meta_151321_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151321 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537595073986645 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
