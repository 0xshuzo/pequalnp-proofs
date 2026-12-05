import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167903_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [3]⟩, ⟨.not, [5]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 11]⟩], 12⟩
end PEqualNP.Outside.L_meta_167903_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_167903 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17365863670465232880 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  let w := PEqualNP.Outside.L_meta_167903_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_167903_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
