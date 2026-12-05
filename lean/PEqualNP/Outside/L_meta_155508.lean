import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155508_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 8]⟩, ⟨.and, [4, 9]⟩, ⟨.or, [10, 7]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 3]⟩], 13⟩

end PEqualNP.Outside.L_meta_155508_aux

open PEqualNP.Outside.L_meta_155508_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155508 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1153185387666010112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
