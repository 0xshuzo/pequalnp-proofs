import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154432_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.not, [1]⟩, ⟨.and, [9, 10]⟩], 11⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_154432_aux

open PEqualNP.Outside.L_meta_154432_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154432 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3689330123044233779 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
