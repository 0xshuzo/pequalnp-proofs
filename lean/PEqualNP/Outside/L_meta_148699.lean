import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148699_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [4, 3]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [4, 2]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩], 11⟩
end PEqualNP.Outside.L_meta_148699_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148699 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1085367287110696704 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_148699_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_148699_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
