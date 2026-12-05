import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145356_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 3]⟩, ⟨.and, [6, 7]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 4]⟩], 10⟩

end PEqualNP.Outside.L_meta_145356_aux

open PEqualNP.Outside.L_meta_145356_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145356 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446463479201071104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
