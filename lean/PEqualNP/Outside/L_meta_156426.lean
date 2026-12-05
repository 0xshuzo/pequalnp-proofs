import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156426_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [2, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_156426_aux

open PEqualNP.Outside.L_meta_156426_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156426 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4593460235581996991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
