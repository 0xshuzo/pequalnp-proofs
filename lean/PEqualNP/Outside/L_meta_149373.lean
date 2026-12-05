import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149373_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.or, [5, 1]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 7]⟩], 12⟩
end PEqualNP.Outside.L_meta_149373_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149373 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (360293490145376055 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_149373_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_149373_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
