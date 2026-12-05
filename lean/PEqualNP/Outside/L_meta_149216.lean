import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149216_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_149216_aux

open PEqualNP.Outside.L_meta_149216_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149216 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302062623687822540 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
