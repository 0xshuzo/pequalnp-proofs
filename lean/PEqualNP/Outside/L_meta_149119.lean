import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149119_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 9]⟩, ⟨.not, [11]⟩, ⟨.and, [12, 7]⟩], 13⟩

end PEqualNP.Outside.L_meta_149119_aux

open PEqualNP.Outside.L_meta_149119_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149119 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (19140299846866176 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
