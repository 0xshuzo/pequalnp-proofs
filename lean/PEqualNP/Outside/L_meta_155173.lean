import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155173_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.or, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_155173_aux

open PEqualNP.Outside.L_meta_155173_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155173 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899618664118520 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
