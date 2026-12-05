import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149245_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149245_aux

open PEqualNP.Outside.L_meta_149245_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689348814456693299 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
