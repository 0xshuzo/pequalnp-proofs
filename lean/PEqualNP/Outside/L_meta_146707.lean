import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146707_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [8, 7]⟩, ⟨.or, [9, 0]⟩, ⟨.not, [10]⟩], 11⟩
end PEqualNP.Outside.L_meta_146707_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_146707 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5787495306402026837 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_146707_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_146707_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
