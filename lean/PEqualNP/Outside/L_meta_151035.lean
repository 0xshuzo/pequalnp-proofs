import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151035_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [10, 10]⟩, ⟨.and, [11, 11]⟩, ⟨.and, [12, 12]⟩], 13⟩
end PEqualNP.Outside.L_meta_151035_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_151035 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18301782248542761200 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  let w := PEqualNP.Outside.L_meta_151035_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_151035_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
