import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168956_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.or, [5, 2]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [8, 7]⟩, ⟨.and, [9, 9]⟩], 10⟩
end PEqualNP.Outside.L_meta_168956_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168956 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321755120402473200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_168956_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_168956_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
