import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141488_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [5, 0]⟩, ⟨.or, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_141488_aux

open PEqualNP.Outside.L_meta_141488_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141488 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445336333752794880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
