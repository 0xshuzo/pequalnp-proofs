import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140540_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [3, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140540_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140540 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6881323756313075583 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_140540_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_140540_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
