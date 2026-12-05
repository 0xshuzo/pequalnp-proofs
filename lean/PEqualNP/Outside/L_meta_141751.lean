import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141751_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [2, 6]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [9, 7]⟩], 10⟩

end PEqualNP.Outside.L_meta_141751_aux

open PEqualNP.Outside.L_meta_141751_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141751 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555195322367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
