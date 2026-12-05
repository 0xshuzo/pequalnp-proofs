import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152054_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [6]⟩, ⟨.and, [8, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_152054_aux

open PEqualNP.Outside.L_meta_152054_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152054 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727563855265792 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
