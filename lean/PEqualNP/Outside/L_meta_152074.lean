import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152074_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [10, 11]⟩, ⟨.and, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_152074_aux

open PEqualNP.Outside.L_meta_152074_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152074 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382472903304 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
