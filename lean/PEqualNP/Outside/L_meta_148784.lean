import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148784_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 5]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 3]⟩], 10⟩

end PEqualNP.Outside.L_meta_148784_aux

open PEqualNP.Outside.L_meta_148784_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148784 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18376374599371718655 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
