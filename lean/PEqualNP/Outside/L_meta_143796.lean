import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143796_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 7]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [12, 5]⟩, ⟨.not, [13]⟩], 14⟩

end PEqualNP.Outside.L_meta_143796_aux

open PEqualNP.Outside.L_meta_143796_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143796 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (859779903 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
