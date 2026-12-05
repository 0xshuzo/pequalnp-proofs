import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140292_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [2, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [7, 9]⟩, ⟨.or, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_140292_aux

open PEqualNP.Outside.L_meta_140292_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140292 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446655039037484805 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
