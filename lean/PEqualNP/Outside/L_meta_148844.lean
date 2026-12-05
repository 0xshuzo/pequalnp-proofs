import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148844_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.and, [2, 5]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [10, 1]⟩], 11⟩

end PEqualNP.Outside.L_meta_148844_aux

open PEqualNP.Outside.L_meta_148844_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148844 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18225166972042923212 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
