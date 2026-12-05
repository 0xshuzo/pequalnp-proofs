import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141565_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [8, 4]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_141565_aux

open PEqualNP.Outside.L_meta_141565_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141565 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1230045648225566719 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
