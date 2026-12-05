import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149030_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [4, 7]⟩, ⟨.or, [1, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [8, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149030_aux

open PEqualNP.Outside.L_meta_149030_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073423216640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
