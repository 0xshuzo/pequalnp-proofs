import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151883_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 4]⟩], 11⟩

end PEqualNP.Outside.L_meta_151883_aux

open PEqualNP.Outside.L_meta_151883_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151883 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838113389422313472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
