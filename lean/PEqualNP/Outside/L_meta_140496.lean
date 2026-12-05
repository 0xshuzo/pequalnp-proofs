import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140496_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_140496_aux

open PEqualNP.Outside.L_meta_140496_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140496 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829383045696716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
