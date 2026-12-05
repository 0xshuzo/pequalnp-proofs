import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158410_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [2]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_158410_aux

open PEqualNP.Outside.L_meta_158410_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4503668347899920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
