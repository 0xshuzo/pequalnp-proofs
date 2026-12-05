import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142671_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [0, 4]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_142671_aux

open PEqualNP.Outside.L_meta_142671_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142671 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641481138401504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
