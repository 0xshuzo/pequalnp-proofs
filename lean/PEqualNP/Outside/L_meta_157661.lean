import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157661_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 0]⟩, ⟨.or, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_157661_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335611420587 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_157661_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_157661_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
