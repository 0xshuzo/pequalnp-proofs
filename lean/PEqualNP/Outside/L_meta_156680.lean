import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156680_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_156680_aux

open PEqualNP.Outside.L_meta_156680_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156680 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (723401730536671882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
