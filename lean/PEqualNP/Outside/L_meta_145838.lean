import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145838_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [5, 3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [0, 5]⟩, ⟨.or, [9, 8]⟩], 10⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_145838_aux

open PEqualNP.Outside.L_meta_145838_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145838 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927600443389952000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
