import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148405_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [11, 10]⟩, ⟨.not, [12]⟩], 13⟩

end PEqualNP.Outside.L_meta_148405_aux

open PEqualNP.Outside.L_meta_148405_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148405 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6727814890474831871 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
