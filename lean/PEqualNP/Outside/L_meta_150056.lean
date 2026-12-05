import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150056_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [4, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [7, 1]⟩, ⟨.and, [8, 6]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_150056_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_150056 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3978710365087676415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_150056_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_150056_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
