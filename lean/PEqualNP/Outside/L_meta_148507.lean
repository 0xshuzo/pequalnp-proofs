import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148507_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [5, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [10, 9]⟩], 11⟩
end PEqualNP.Outside.L_meta_148507_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148507 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699973487531982796 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_148507_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_148507_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
