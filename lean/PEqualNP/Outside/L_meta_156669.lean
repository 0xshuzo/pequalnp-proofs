import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156669_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_156669_aux

open PEqualNP.Outside.L_meta_156669_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216961135743008682 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
