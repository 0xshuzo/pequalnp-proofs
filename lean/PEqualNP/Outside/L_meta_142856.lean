import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142856_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [9, 1]⟩], 10⟩

end PEqualNP.Outside.L_meta_142856_aux

open PEqualNP.Outside.L_meta_142856_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_142856 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723555192175820 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
