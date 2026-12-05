import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158636_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.not, [5]⟩, ⟨.or, [11, 10]⟩, ⟨.or, [12, 8]⟩], 13⟩

end PEqualNP.Outside.L_meta_158636_aux

open PEqualNP.Outside.L_meta_158636_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158636 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239903800098815 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
