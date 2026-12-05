import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154993_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 5]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_154993_aux

open PEqualNP.Outside.L_meta_154993_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154993 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844489355624463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
