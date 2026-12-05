import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149861_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [12, 0]⟩], 13⟩

end PEqualNP.Outside.L_meta_149861_aux

open PEqualNP.Outside.L_meta_149861_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149861 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829379609731104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
