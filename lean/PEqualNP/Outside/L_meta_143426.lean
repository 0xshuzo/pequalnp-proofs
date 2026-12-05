import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143426_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [8, 0]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_143426_aux

open PEqualNP.Outside.L_meta_143426_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148916898849707863 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
