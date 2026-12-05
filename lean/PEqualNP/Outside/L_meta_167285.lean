import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167285_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [4, 2]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 0]⟩, ⟨.or, [10, 3]⟩, ⟨.and, [11, 11]⟩, ⟨.and, [12, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_167285_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18422818335612731391 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let w := PEqualNP.Outside.L_meta_167285_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_167285_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
