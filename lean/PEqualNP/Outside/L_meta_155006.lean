import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155006_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [10, 0]⟩], 11⟩

end PEqualNP.Outside.L_meta_155006_aux

open PEqualNP.Outside.L_meta_155006_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155006 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12288822045768854026 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
