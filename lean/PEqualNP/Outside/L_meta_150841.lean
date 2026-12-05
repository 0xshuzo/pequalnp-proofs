import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150841_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [3, 0]⟩, ⟨.and, [7, 5]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_150841_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150841 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446603336221196287 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_150841_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_150841_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
