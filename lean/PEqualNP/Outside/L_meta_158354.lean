import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158354_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [2, 0]⟩, ⟨.or, [5, 4]⟩, ⟨.and, [7, 2]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 6]⟩], 11⟩
end PEqualNP.Outside.L_meta_158354_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_158354 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12655308057587285920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_158354_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_158354_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
