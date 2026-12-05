import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_157340_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [3, 0]⟩, ⟨.or, [6, 5]⟩, ⟨.not, [4]⟩, ⟨.and, [1, 8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 10]⟩], 12⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_157340_aux

open PEqualNP.Outside.L_meta_157340_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_157340 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (225176545429504 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
