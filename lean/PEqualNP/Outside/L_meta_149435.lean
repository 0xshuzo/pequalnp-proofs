import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149435_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [1, 9]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_149435_aux

open PEqualNP.Outside.L_meta_149435_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149435 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17063273453412417535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
