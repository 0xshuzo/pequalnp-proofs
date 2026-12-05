import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170272_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [1, 0]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [8, 5]⟩, ⟨.not, [9]⟩], 10⟩
end PEqualNP.Outside.L_meta_170272_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_170272 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (117964799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_170272_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_170272_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
