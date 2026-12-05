import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149092_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [4]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [1, 6]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 5]⟩], 11⟩

end PEqualNP.Outside.L_meta_149092_aux

open PEqualNP.Outside.L_meta_149092_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149092 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9223513324098945024 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
