import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144033_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [0, 8]⟩, ⟨.or, [9, 3]⟩, ⟨.or, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_144033_aux

open PEqualNP.Outside.L_meta_144033_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144033 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703849896 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
