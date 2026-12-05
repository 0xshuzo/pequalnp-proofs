import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150867_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 1]⟩, ⟨.and, [11, 7]⟩], 12⟩

end PEqualNP.Outside.L_meta_150867_aux

open PEqualNP.Outside.L_meta_150867_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150867 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746767274757796092 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
