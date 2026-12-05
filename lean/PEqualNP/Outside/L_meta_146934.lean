import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146934_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 0]⟩, ⟨.or, [9, 2]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146934_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146934 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700864358155525 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_146934_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_146934_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
