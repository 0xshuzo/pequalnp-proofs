import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160247_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 4]⟩], 10⟩
end PEqualNP.Outside.L_meta_160247_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_160247 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (287948902047350784 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  let w := PEqualNP.Outside.L_meta_160247_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_160247_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
