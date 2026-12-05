import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155246_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 2]⟩], 12⟩

end PEqualNP.Outside.L_meta_155246_aux

open PEqualNP.Outside.L_meta_155246_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155246 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17723337930102403569 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
