import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151059_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [4]⟩, ⟨.or, [1, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 8]⟩], 11⟩
end PEqualNP.Outside.L_meta_151059_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151059 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1022202216448 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_151059_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_151059_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
