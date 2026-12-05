import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149238_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 5]⟩, ⟨.or, [6, 4]⟩, ⟨.not, [0]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [9, 8]⟩], 10⟩

end PEqualNP.Outside.L_meta_149238_aux

open PEqualNP.Outside.L_meta_149238_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914669761679440 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
