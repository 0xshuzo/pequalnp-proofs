import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139931_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [7]⟩, ⟨.and, [5, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_139931_aux

open PEqualNP.Outside.L_meta_139931_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139931 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2242545357458243584 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
