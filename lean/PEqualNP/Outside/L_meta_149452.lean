import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_149452_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_149452_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_149452 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (5476377148157591552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_149452_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_149452_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
