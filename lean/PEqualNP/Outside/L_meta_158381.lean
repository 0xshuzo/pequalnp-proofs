import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158381_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 0]⟩, ⟨.and, [1, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 6]⟩], 11⟩
end PEqualNP.Outside.L_meta_158381_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158381 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446739675663037439 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_158381_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_158381_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
