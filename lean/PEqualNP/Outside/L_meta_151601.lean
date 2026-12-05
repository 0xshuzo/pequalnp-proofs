import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151601_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_151601_aux

open PEqualNP.Outside.L_meta_151601_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151601 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374963559453992960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
