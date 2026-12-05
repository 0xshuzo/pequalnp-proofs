import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157649_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [6, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_157649_aux

open PEqualNP.Outside.L_meta_157649_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157649 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470883921919 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
