import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143755_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [4, 0]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 6]⟩], 9⟩
end PEqualNP.Outside.L_meta_143755_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143755 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (66991920646062284 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_143755_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_143755_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
