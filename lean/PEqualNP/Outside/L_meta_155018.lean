import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155018_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [0, 6]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_155018_aux

open PEqualNP.Outside.L_meta_155018_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155018 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374967404892520447 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
