import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157418_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.and, [2, 0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [6, 9]⟩, ⟨.and, [9, 7]⟩, ⟨.or, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_157418_aux

open PEqualNP.Outside.L_meta_157418_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157418 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217021051090174847 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
