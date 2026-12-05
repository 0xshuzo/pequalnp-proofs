import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153564_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_153564_aux

open PEqualNP.Outside.L_meta_153564_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153564 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658117350051020800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
