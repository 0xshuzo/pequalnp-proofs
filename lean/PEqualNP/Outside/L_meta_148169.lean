import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148169_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_148169_aux

open PEqualNP.Outside.L_meta_148169_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073453760512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
