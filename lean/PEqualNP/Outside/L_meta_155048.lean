import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155048_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [4, 9]⟩, ⟨.and, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_155048_aux

open PEqualNP.Outside.L_meta_155048_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155048 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757170958595522628 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
