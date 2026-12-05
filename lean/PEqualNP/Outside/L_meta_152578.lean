import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152578_aux
def witness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.or, [0, 6]⟩, ⟨.not, [7]⟩, ⟨.not, [5]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 8]⟩, ⟨.or, [11, 10]⟩], 12⟩
theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
end PEqualNP.Outside.L_meta_152578_aux

open PEqualNP.Outside.L_meta_152578_aux in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152578 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446649520004530005 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨witness, basis, ?_, ?_⟩
  · decide
  · decide +kernel
