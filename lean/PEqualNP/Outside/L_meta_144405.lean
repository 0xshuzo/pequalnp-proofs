import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144405_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_144405_aux

open PEqualNP.Outside.L_meta_144405_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138402815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
