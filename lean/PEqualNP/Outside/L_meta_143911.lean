import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143911_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.or, [2, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_143911_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143911 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16515324 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_143911_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_143911_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
