import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155016_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_155016_aux

open PEqualNP.Outside.L_meta_155016_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866614321151 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
