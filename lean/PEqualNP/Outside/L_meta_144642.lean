import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144642_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [4]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [6, 7]⟩], 8⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_144642_aux

open PEqualNP.Outside.L_meta_144642_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144642 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (281470681805040 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
