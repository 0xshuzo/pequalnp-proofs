import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149875_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩

end PEqualNP.Outside.L_meta_149875_aux

open PEqualNP.Outside.L_meta_149875_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149875 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71777217146716415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
