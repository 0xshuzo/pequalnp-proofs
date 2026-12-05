import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154912_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_154912_aux

open PEqualNP.Outside.L_meta_154912_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154912 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15084192693461832021 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
