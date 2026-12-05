import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148834_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [4, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_148834_aux

open PEqualNP.Outside.L_meta_148834_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148834 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379189027015294720 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
