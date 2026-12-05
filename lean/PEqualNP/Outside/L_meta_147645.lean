import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147645_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.not, [2]⟩, ⟨.or, [5, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [9, 7]⟩], 10⟩
end PEqualNP.Outside.L_meta_147645_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147645 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518497387010 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_147645_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_147645_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
