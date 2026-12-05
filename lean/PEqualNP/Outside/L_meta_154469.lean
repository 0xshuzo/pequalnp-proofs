import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154469_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [0]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 5]⟩], 10⟩

end PEqualNP.Outside.L_meta_154469_aux

open PEqualNP.Outside.L_meta_154469_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154469 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070840668160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
