import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144669_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 5]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_144669_aux

open PEqualNP.Outside.L_meta_144669_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144669 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (50541363 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
