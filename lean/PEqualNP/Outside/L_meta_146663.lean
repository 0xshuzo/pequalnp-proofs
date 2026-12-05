import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146663_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [1, 10]⟩, ⟨.or, [11, 9]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [13, 12]⟩], 14⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_146663_aux

open PEqualNP.Outside.L_meta_146663_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146663 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441395967496092908 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
