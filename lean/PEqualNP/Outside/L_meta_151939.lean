import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151939_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 8]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 1]⟩], 12⟩

end PEqualNP.Outside.L_meta_151939_aux

open PEqualNP.Outside.L_meta_151939_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151939 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750495668128975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
