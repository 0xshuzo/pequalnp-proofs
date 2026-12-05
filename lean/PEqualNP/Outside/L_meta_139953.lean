import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139953_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 10]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [5, 13]⟩], 14⟩

end PEqualNP.Outside.L_meta_139953_aux

open PEqualNP.Outside.L_meta_139953_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139953 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17917849259575607296 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
