import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141924_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [4, 7]⟩, ⟨.or, [8, 5]⟩], 9⟩

end PEqualNP.Outside.L_meta_141924_aux

open PEqualNP.Outside.L_meta_141924_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073136832512 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
