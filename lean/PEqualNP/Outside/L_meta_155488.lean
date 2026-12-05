import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155488_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [3, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_155488_aux

open PEqualNP.Outside.L_meta_155488_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5476460713188838400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
