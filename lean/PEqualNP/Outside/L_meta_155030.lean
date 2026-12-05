import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155030_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [8, 1]⟩, ⟨.or, [1, 0]⟩, ⟨.not, [2]⟩, ⟨.and, [11, 10]⟩, ⟨.or, [9, 12]⟩], 13⟩

end PEqualNP.Outside.L_meta_155030_aux

open PEqualNP.Outside.L_meta_155030_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155030 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14902075329765887630 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
