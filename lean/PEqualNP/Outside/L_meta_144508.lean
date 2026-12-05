import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144508_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 5]⟩, ⟨.not, [0]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_144508_aux

open PEqualNP.Outside.L_meta_144508_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246668660735 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
