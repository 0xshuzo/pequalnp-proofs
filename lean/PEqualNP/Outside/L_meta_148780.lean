import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148780_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_148780_aux

open PEqualNP.Outside.L_meta_148780_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148780 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080933180053192448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
