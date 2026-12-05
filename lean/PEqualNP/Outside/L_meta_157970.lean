import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157970_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [2, 4]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 1]⟩], 10⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_157970_aux

open PEqualNP.Outside.L_meta_157970_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157970 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4919131753123990732 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
