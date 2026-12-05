import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148057_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.or, [9, 0]⟩], 10⟩

end PEqualNP.Outside.L_meta_148057_aux

open PEqualNP.Outside.L_meta_148057_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148057 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18350760741556649898 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
