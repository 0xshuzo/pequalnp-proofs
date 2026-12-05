import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168089_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [3, 0]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [9, 8]⟩, ⟨.and, [10, 5]⟩, ⟨.not, [4]⟩, ⟨.or, [12, 11]⟩], 13⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_168089_aux

open PEqualNP.Outside.L_meta_168089_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_168089 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (67272515138945023 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
