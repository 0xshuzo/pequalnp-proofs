import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154195_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.not, [1]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_154195_aux

open PEqualNP.Outside.L_meta_154195_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154195 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527612318426346240 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
