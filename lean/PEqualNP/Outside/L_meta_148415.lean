import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148415_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_148415_aux

open PEqualNP.Outside.L_meta_148415_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148415 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336677350833400 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
