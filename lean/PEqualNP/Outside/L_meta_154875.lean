import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154875_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_154875_aux

open PEqualNP.Outside.L_meta_154875_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4294966527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
