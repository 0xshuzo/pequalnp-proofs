import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144062_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩], 9⟩

end PEqualNP.Outside.L_meta_144062_aux

open PEqualNP.Outside.L_meta_144062_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144062 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9857404097597852876 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
