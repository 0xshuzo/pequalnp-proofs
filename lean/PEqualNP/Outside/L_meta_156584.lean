import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156584_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 9]⟩, ⟨.or, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_156584_aux

open PEqualNP.Outside.L_meta_156584_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156584 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297641736699297984 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
