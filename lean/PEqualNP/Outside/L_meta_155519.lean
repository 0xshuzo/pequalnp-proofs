import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155519_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_155519_aux

open PEqualNP.Outside.L_meta_155519_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155519 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297904149263723178 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
