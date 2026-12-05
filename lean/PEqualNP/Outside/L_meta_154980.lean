import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154980_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.and, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_154980_aux

open PEqualNP.Outside.L_meta_154980_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154980 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72001295606611968 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
