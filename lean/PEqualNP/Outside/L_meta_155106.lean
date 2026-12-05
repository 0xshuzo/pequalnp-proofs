import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155106_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [2, 6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155106_aux

open PEqualNP.Outside.L_meta_155106_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155106 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361789168633795925 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
