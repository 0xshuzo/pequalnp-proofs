import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145661_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 10]⟩, ⟨.and, [11, 11]⟩, ⟨.and, [12, 12]⟩, ⟨.and, [13, 13]⟩], 14⟩
end PEqualNP.Outside.L_meta_145661_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_145661 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779282406536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  let w := PEqualNP.Outside.L_meta_145661_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_145661_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
