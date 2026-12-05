import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150278_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [8, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_150278_aux

open PEqualNP.Outside.L_meta_150278_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150278 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388627985093888 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
