import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147866_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.not, [3]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_147866_aux

open PEqualNP.Outside.L_meta_147866_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147866 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14762743365130767583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
