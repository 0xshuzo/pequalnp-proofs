import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149445_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 6]⟩], 12⟩

end PEqualNP.Outside.L_meta_149445_aux

open PEqualNP.Outside.L_meta_149445_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149445 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18230567980175981820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
