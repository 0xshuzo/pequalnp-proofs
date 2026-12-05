import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157744_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [9, 5]⟩], 10⟩
end PEqualNP.Outside.L_meta_157744_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157744 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072300243967 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_157744_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_157744_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
