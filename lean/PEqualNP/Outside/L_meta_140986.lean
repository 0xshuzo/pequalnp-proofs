import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140986_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.not, [0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_140986_aux

open PEqualNP.Outside.L_meta_140986_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140986 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148837424774844175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
