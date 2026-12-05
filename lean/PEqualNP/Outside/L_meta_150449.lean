import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150449_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 4]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 3]⟩], 11⟩

end PEqualNP.Outside.L_meta_150449_aux

open PEqualNP.Outside.L_meta_150449_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150449 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8575040609486678528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
