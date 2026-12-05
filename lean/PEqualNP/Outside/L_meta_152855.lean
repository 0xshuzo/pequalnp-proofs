import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152855_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [4, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 3]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 10]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_152855_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152855 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18408463472581935104 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_152855_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_152855_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
