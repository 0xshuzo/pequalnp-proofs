import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153093_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [10, 7]⟩, ⟨.and, [11, 9]⟩], 12⟩

end PEqualNP.Outside.L_meta_153093_aux

open PEqualNP.Outside.L_meta_153093_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153093 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4042322112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
