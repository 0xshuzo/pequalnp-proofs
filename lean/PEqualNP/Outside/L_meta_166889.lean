import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166889_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 10]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166889_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166889 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18373747500747893248 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_166889_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_166889_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
