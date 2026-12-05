import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155507_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_155507_aux

open PEqualNP.Outside.L_meta_155507_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155507 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12303740356985334442 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
