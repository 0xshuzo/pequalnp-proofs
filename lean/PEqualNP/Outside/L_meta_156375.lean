import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_156375_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [2]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_156375_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_156375 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658038271016959 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_156375_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_156375_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
