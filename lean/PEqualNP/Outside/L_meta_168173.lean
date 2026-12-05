import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168173_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [2, 6]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩
end PEqualNP.Outside.L_meta_168173_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168173 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659548183794286591 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_168173_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_168173_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
