import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148886_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩, ⟨.or, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_148886_aux

open PEqualNP.Outside.L_meta_148886_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148886 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073703980975 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
