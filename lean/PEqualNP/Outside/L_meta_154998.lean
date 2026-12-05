import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154998_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [6, 4]⟩, ⟨.or, [3, 7]⟩, ⟨.not, [8]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_154998_aux

open PEqualNP.Outside.L_meta_154998_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154998 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829675962466303 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
