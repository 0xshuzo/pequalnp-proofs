import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147622_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 1]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 9]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_147622_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147622 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641480329949424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_147622_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_147622_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
