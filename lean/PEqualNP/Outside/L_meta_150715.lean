import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150715_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 1]⟩, ⟨.or, [10, 9]⟩], 11⟩

end PEqualNP.Outside.L_meta_150715_aux

open PEqualNP.Outside.L_meta_150715_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150715 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14834106574642697557 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
