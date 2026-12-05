import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164585_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 2]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 0]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_164585_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_164585 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18062529553678467072 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_164585_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_164585_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
