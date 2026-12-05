import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150851_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_150851_aux

open PEqualNP.Outside.L_meta_150851_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150851 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5836683810128793856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
