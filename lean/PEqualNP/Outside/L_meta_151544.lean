import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151544_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_151544_aux

open PEqualNP.Outside.L_meta_151544_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151544 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2459659699482556279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
