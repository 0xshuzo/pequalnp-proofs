import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151234_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_151234_aux

open PEqualNP.Outside.L_meta_151234_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151234 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1970354909544567 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
