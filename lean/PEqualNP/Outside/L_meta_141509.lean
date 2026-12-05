import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141509_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.or, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_141509_aux

open PEqualNP.Outside.L_meta_141509_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141509 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864191041295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
