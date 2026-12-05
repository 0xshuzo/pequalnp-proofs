import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151360_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_151360_aux

open PEqualNP.Outside.L_meta_151360_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151360 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (215929785799353087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
