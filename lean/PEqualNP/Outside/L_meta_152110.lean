import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152110_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [6, 2]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [9]⟩], 10⟩

end PEqualNP.Outside.L_meta_152110_aux

open PEqualNP.Outside.L_meta_152110_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152110 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (364516687699969535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
