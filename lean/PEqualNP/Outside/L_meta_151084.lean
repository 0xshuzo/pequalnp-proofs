import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151084_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_151084_aux

open PEqualNP.Outside.L_meta_151084_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151084 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14829509151318933504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
