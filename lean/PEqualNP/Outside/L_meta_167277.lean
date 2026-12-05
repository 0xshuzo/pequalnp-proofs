import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167277_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [11, 3]⟩], 12⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_167277_aux

open PEqualNP.Outside.L_meta_167277_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167277 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446181115155054421 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
