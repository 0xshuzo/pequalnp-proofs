import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143378_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [2]⟩, ⟨.not, [5]⟩, ⟨.or, [7, 3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [9, 8]⟩], 10⟩
end PEqualNP.Outside.L_meta_143378_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143378 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743042917400575 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_143378_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_143378_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
