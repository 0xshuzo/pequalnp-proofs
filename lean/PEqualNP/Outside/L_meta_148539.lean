import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148539_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.or, [8, 1]⟩, ⟨.and, [9, 7]⟩], 10⟩
end PEqualNP.Outside.L_meta_148539_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_148539 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889363960014106350 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_148539_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_148539_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
