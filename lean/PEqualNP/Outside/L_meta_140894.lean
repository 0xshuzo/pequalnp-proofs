import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140894_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_140894_aux

open PEqualNP.Outside.L_meta_140894_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140894 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073170575327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
