import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148579_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [5, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 7]⟩], 11⟩

end PEqualNP.Outside.L_meta_148579_aux

open PEqualNP.Outside.L_meta_148579_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148579 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13455254483843940352 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
