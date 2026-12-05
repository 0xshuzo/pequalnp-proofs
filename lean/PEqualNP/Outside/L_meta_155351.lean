import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155351_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [3, 7]⟩, ⟨.not, [0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 6]⟩], 13⟩

end PEqualNP.Outside.L_meta_155351_aux

open PEqualNP.Outside.L_meta_155351_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155351 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62487440549347327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
