import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149169_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [5, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [6, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149169_aux

open PEqualNP.Outside.L_meta_149169_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149169 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15987163845438558288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
