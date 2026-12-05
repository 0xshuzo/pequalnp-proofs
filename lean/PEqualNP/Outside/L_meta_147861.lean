import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147861_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 0]⟩, ⟨.and, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_147861_aux

open PEqualNP.Outside.L_meta_147861_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838265711300968448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
