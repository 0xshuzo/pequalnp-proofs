import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155408_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [11, 0]⟩, ⟨.and, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155408_aux

open PEqualNP.Outside.L_meta_155408_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155408 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11577066522262110336 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
