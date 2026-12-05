import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154882_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.not, [7]⟩, ⟨.and, [0, 8]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_154882_aux

open PEqualNP.Outside.L_meta_154882_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154882 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (270295176902101 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
