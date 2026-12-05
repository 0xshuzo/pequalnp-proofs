import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158955_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 5]⟩, ⟨.and, [3, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [7, 10]⟩, ⟨.or, [11, 9]⟩], 12⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_158955_aux

open PEqualNP.Outside.L_meta_158955_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158955 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18369901404978085887 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
