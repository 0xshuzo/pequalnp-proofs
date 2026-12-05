import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158552_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.and, [11, 11]⟩, ⟨.and, [12, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_158552_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158552 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3675217672255307535 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let w := PEqualNP.Outside.L_meta_158552_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_158552_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
