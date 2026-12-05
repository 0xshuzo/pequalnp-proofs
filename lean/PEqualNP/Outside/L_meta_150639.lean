import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150639_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_150639_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150639 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408462892752437119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_150639_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_150639_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
