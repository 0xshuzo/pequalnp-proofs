import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154951_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [5]⟩, ⟨.or, [6, 3]⟩, ⟨.or, [2, 0]⟩, ⟨.and, [8, 4]⟩, ⟨.and, [9, 7]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 11]⟩, ⟨.and, [12, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_154951_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_154951 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (432345560016879615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let w := PEqualNP.Outside.L_meta_154951_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_154951_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
