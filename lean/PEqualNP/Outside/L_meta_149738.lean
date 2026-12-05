import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149738_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩

end PEqualNP.Outside.L_meta_149738_aux

open PEqualNP.Outside.L_meta_149738_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149738 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3659230532665357 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
