import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141486_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 4]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_141486_aux

open PEqualNP.Outside.L_meta_141486_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141486 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977061235200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
