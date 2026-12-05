import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156363_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156363_aux

open PEqualNP.Outside.L_meta_156363_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156363 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1431656279 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
