import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151010_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [0, 5]⟩, ⟨.and, [8, 9]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_151010_aux

open PEqualNP.Outside.L_meta_151010_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151010 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379752299091263232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
