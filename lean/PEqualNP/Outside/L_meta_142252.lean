import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142252_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 2]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_142252_aux

open PEqualNP.Outside.L_meta_142252_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142252 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281479524323087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
