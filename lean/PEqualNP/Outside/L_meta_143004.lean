import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143004_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [8, 7]⟩], 9⟩

end PEqualNP.Outside.L_meta_143004_aux

open PEqualNP.Outside.L_meta_143004_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143004 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14954993707731570570 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
