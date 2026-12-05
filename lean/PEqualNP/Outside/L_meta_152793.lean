import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152793_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [7, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [10, 6]⟩, ⟨.not, [11]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_152793_aux

open PEqualNP.Outside.L_meta_152793_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152793 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (187604171532800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
