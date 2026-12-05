import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151410_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 4]⟩, ⟨.or, [3, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.or, [12, 4]⟩], 13⟩

end PEqualNP.Outside.L_meta_151410_aux

open PEqualNP.Outside.L_meta_151410_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151410 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743665687654560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
