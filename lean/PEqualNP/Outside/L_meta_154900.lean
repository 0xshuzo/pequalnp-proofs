import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154900_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154900_aux

open PEqualNP.Outside.L_meta_154900_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154900 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (2701131775 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
