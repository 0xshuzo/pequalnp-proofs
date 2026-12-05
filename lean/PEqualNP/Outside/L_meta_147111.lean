import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147111_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.not, [3]⟩, ⟨.or, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 8]⟩], 11⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_147111_aux

open PEqualNP.Outside.L_meta_147111_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_147111 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (62206922763132381 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
