import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155587_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.and, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_155587_aux

open PEqualNP.Outside.L_meta_155587_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155587 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (224300372101120 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
