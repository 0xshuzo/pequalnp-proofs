import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147346_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [4, 2]⟩, ⟨.and, [3, 1]⟩, ⟨.and, [7, 0]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_147346_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147346 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744071696318464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_147346_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_147346_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
