import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155670_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [5, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 4]⟩, ⟨.or, [9, 6]⟩, ⟨.and, [10, 10]⟩], 11⟩
end PEqualNP.Outside.L_meta_155670_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_155670 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446727516610560255 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  let w := PEqualNP.Outside.L_meta_155670_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_155670_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
