import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149431_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 6]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149431_aux

open PEqualNP.Outside.L_meta_149431_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149431 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1277634414443696571 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
