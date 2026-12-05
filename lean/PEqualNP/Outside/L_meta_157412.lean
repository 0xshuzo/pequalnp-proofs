import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157412_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 6]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_157412_aux

open PEqualNP.Outside.L_meta_157412_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157412 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14411517952210743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
