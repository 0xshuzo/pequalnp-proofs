import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155244_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_155244_aux

open PEqualNP.Outside.L_meta_155244_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155244 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (117929847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
