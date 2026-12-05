import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148991_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.or, [7, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_148991_aux

open PEqualNP.Outside.L_meta_148991_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148991 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527687376705508693 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
