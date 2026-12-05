import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152285_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_152285_aux

open PEqualNP.Outside.L_meta_152285_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152285 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361650277231423728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
