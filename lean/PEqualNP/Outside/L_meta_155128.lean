import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155128_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 5]⟩], 12⟩

end PEqualNP.Outside.L_meta_155128_aux

open PEqualNP.Outside.L_meta_155128_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155128 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070845125973 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
