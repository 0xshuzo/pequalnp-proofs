import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150355_aux

def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [0]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 5]⟩, ⟨.or, [9, 6]⟩], 10⟩

end PEqualNP.Outside.L_meta_150355_aux

open PEqualNP.Outside.L_meta_150355_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071414445875 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  unfold PEqualNP.MetaComplexity.HasCircuitSize
  refine ⟨witness, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, witness]
  · decide +kernel
  · decide +kernel
