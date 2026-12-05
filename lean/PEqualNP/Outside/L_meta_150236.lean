import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150236_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_150236_aux

open PEqualNP.Outside.L_meta_150236_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150236 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216958927849049292 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
