import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169764_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.or, [2, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.not, [3]⟩, ⟨.or, [9, 4]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 5]⟩], 12⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_169764_aux

open PEqualNP.Outside.L_meta_169764_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169764 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446182214677823488 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
