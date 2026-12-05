import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144016_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [3, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩], 11⟩

end PEqualNP.Outside.L_meta_144016_aux

open PEqualNP.Outside.L_meta_144016_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144016 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (10376293539582574591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
