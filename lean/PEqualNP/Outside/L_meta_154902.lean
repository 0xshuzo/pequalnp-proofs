import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154902_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_154902_aux

open PEqualNP.Outside.L_meta_154902_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154902 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3980961341346117503 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
