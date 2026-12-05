import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151625_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_151625_aux

open PEqualNP.Outside.L_meta_151625_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151625 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11673508357880195584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
