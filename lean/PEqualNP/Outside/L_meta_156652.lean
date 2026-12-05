import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156652_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [1, 5]⟩, ⟨.and, [7, 8]⟩, ⟨.and, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_156652_aux

open PEqualNP.Outside.L_meta_156652_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156652 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153140205805142144 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
