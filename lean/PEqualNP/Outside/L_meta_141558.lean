import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141558_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_141558_aux

open PEqualNP.Outside.L_meta_141558_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141558 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18086450601666805760 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
