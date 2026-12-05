import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166595_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [3, 1]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 10]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_166595_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_166595 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17197558131071839914 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_166595_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_166595_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
