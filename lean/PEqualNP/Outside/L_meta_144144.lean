import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144144_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [1, 4]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [2, 8]⟩], 9⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_144144_aux

open PEqualNP.Outside.L_meta_144144_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144144 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11529355786241212416 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
