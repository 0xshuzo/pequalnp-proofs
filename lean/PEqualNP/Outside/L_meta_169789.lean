import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_169789_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [5, 0]⟩, ⟨.and, [4, 2]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [7, 9]⟩, ⟨.not, [10]⟩], 11⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_169789_aux

open PEqualNP.Outside.L_meta_169789_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_169789 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6869677551455830015 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
