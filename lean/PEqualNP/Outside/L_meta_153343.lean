import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153343_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.and, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_153343_aux

open PEqualNP.Outside.L_meta_153343_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153343 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (720762857356001280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
