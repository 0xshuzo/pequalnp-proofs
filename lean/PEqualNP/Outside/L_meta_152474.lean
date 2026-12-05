import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152474_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [0, 7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152474_aux

open PEqualNP.Outside.L_meta_152474_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152474 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4222146126479365 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
