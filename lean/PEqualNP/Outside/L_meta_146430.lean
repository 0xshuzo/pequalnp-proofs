import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146430_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146430_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146430 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8502644361018693119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_146430_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_146430_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
