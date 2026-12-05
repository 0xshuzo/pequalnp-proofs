import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152290_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 5]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [0, 1]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_152290_aux

open PEqualNP.Outside.L_meta_152290_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152290 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689311284745015569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
