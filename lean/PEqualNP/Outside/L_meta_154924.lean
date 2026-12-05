import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154924_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_154924_aux

open PEqualNP.Outside.L_meta_154924_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069431492607 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
