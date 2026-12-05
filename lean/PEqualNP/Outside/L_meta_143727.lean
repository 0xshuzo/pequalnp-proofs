import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143727_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [2]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [4, 8]⟩], 9⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_143727_aux

open PEqualNP.Outside.L_meta_143727_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_143727 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18378908608600473600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
