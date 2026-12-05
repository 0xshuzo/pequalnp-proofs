import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151250_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_151250_aux

open PEqualNP.Outside.L_meta_151250_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151250 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555195321597 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
