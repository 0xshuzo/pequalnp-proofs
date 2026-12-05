import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155166_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 4]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_155166_aux

open PEqualNP.Outside.L_meta_155166_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155166 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6845471433770926080 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
