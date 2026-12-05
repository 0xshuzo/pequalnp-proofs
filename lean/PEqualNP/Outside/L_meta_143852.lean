import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143852_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [2, 1]⟩, ⟨.and, [4, 6]⟩, ⟨.and, [8, 7]⟩], 9⟩
end PEqualNP.Outside.L_meta_143852_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143852 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4629700418014806016 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_143852_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_143852_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
