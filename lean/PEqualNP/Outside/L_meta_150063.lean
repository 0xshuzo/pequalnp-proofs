import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150063_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [3]⟩, ⟨.and, [1, 7]⟩, ⟨.or, [5, 0]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [6, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_150063_aux

open PEqualNP.Outside.L_meta_150063_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150063 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085102592487197198 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
