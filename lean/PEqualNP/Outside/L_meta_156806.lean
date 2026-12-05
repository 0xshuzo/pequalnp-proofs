import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156806_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 0]⟩, ⟨.and, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_156806_aux

open PEqualNP.Outside.L_meta_156806_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156806 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14468034289368825856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
