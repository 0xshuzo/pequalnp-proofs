import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155613_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 4]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [6, 9]⟩, ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_155613_aux

open PEqualNP.Outside.L_meta_155613_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155613 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17578658688216002800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
