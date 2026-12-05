import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149393_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [5, 6]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [4, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_149393_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149393 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687779371073728 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_149393_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_149393_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
