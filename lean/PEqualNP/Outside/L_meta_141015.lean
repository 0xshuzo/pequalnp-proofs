import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141015_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [1, 4]⟩, ⟨.not, [2]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [3, 8]⟩], 9⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_141015_aux

open PEqualNP.Outside.L_meta_141015_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_141015 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18433232244032143119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
