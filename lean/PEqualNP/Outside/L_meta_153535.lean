import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_153535_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [4]⟩, ⟨.not, [6]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 3]⟩], 12⟩

end PEqualNP.Outside.L_meta_153535_aux

open PEqualNP.Outside.L_meta_153535_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_153535 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080968368451813120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
