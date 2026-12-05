import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149946_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [3, 7]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_149946_aux

open PEqualNP.Outside.L_meta_149946_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149946 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18398823238086279232 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
