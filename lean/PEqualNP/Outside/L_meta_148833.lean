import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148833_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 4]⟩], 12⟩

end PEqualNP.Outside.L_meta_148833_aux

open PEqualNP.Outside.L_meta_148833_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148833 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446654940253236974 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
