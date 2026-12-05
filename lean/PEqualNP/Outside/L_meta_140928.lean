import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140928_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 4]⟩, ⟨.not, [8]⟩], 9⟩
end PEqualNP.Outside.L_meta_140928_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_140928 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069667291135 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_140928_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_140928_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
