import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155051_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 10]⟩], 13⟩

end PEqualNP.Outside.L_meta_155051_aux

open PEqualNP.Outside.L_meta_155051_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6144128444105249860 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
