import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148848_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_148848_aux

open PEqualNP.Outside.L_meta_148848_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148848 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374966859381406976 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
