import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147081_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [4, 3]⟩, ⟨.and, [1, 0]⟩, ⟨.and, [7, 6]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_147081_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147081 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8138269440241303552 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_147081_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_147081_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
