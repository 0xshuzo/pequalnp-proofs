import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151017_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.not, [2]⟩, ⟨.or, [7, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [9, 10]⟩, ⟨.not, [7]⟩, ⟨.and, [12, 11]⟩], 13⟩

end PEqualNP.Outside.L_meta_151017_aux

open PEqualNP.Outside.L_meta_151017_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (264917609410800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
