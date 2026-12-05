import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149905_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [4, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_149905_aux

open PEqualNP.Outside.L_meta_149905_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149905 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (228492260147199 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
