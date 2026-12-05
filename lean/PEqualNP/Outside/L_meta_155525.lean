import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155525_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.or, [3, 10]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 5]⟩], 13⟩

end PEqualNP.Outside.L_meta_155525_aux

open PEqualNP.Outside.L_meta_155525_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155525 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069427101887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
