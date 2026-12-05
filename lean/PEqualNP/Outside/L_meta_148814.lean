import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148814_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [3, 6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 2]⟩], 11⟩

end PEqualNP.Outside.L_meta_148814_aux

open PEqualNP.Outside.L_meta_148814_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148814 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787213827046134000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
