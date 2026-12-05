import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143310_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.not, [9]⟩, ⟨.not, [3]⟩, ⟨.or, [11, 10]⟩], 12⟩

end PEqualNP.Outside.L_meta_143310_aux

open PEqualNP.Outside.L_meta_143310_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143310 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374685380076108543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
