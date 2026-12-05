import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149039_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [3, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.not, [7]⟩, ⟨.or, [3, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_149039_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149039 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1138566057721397196 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_149039_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_149039_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
