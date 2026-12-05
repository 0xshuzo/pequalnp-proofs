import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148479_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 2]⟩], 10⟩

end PEqualNP.Outside.L_meta_148479_aux

open PEqualNP.Outside.L_meta_148479_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148479 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086455925207280 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
