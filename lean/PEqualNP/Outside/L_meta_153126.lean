import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153126_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [0, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [10, 8]⟩], 11⟩

end PEqualNP.Outside.L_meta_153126_aux

open PEqualNP.Outside.L_meta_153126_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153126 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (578721382704089088 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
