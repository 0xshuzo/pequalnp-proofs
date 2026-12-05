import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141421_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.or, [8, 5]⟩], 9⟩
end PEqualNP.Outside.L_meta_141421_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141421 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073530635605 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_141421_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_141421_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
