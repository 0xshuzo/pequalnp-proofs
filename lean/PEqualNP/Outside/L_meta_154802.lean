import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154802_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 8]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [10, 2]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_154802_aux

open PEqualNP.Outside.L_meta_154802_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154802 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744009280913152 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
