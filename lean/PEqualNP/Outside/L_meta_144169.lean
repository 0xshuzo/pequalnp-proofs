import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144169_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 2]⟩, ⟨.or, [5, 6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 8]⟩], 9⟩

end PEqualNP.Outside.L_meta_144169_aux

open PEqualNP.Outside.L_meta_144169_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914691236189520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
