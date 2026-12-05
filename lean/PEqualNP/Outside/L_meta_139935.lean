import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_139935_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.or, [3, 2]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩], 9⟩
end PEqualNP.Outside.L_meta_139935_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_139935 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14758239693347684367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_139935_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_139935_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
