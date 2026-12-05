import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144701_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [4, 3]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [7, 9]⟩], 10⟩

end PEqualNP.Outside.L_meta_144701_aux

open PEqualNP.Outside.L_meta_144701_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144701 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18437984131410296832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
