import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140895_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 3]⟩], 9⟩

end PEqualNP.Outside.L_meta_140895_aux

open PEqualNP.Outside.L_meta_140895_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140895 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18442520853825519360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
