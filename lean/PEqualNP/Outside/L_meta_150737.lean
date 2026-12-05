import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150737_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150737_aux

open PEqualNP.Outside.L_meta_150737_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150737 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374687574904996095 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
