import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155158_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [6, 11]⟩, ⟨.or, [12, 2]⟩], 13⟩

end PEqualNP.Outside.L_meta_155158_aux

open PEqualNP.Outside.L_meta_155158_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155158 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17721929451579699440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
