import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156200_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [5, 1]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 0]⟩, ⟨.or, [10, 4]⟩, ⟨.or, [11, 7]⟩], 12⟩
end PEqualNP.Outside.L_meta_156200_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156200 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446501236258614187 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_156200_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_156200_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
