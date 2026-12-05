import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151986_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151986_aux

open PEqualNP.Outside.L_meta_151986_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629771064853921791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
