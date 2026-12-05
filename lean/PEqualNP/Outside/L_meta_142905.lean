import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142905_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_142905_aux

open PEqualNP.Outside.L_meta_142905_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (24056726010820471 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
