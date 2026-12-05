import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155026_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155026_aux

open PEqualNP.Outside.L_meta_155026_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155026 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196760605161701568 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
