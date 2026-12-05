import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158365_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 3]⟩, ⟨.or, [9, 11]⟩, ⟨.and, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_158365_aux

open PEqualNP.Outside.L_meta_158365_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158365 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437136395073801420 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
