import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151556_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 10]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 9]⟩], 13⟩

end PEqualNP.Outside.L_meta_151556_aux

open PEqualNP.Outside.L_meta_151556_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13479611453832953856 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
