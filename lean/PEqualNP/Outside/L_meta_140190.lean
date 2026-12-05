import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140190_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [4, 10]⟩], 11⟩

end PEqualNP.Outside.L_meta_140190_aux

open PEqualNP.Outside.L_meta_140190_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140190 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17221202029120978944 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
