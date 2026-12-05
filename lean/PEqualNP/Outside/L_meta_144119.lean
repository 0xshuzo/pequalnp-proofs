import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144119_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 0]⟩], 12⟩

end PEqualNP.Outside.L_meta_144119_aux

open PEqualNP.Outside.L_meta_144119_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297829382428295168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
