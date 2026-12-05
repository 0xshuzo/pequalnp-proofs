import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151559_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_151559_aux

open PEqualNP.Outside.L_meta_151559_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151559 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294967091 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
