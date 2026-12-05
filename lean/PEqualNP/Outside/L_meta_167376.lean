import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167376_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 7]⟩], 10⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_167376_aux

open PEqualNP.Outside.L_meta_167376_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167376 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361393120612253695 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
