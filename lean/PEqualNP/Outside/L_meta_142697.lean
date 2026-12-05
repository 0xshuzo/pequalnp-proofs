import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142697_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 4]⟩], 9⟩

end PEqualNP.Outside.L_meta_142697_aux

open PEqualNP.Outside.L_meta_142697_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142697 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422537230001766400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
