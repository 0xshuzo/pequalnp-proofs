import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144424_aux
open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [5, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 8]⟩], 9⟩
end PEqualNP.Outside.L_meta_144424_aux

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144424 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3746770589600186367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  let w := PEqualNP.Outside.L_meta_144424_aux.witness
  refine ⟨w, ?_, by decide, by decide +kernel⟩
  intro g hg
  simp only [w, PEqualNP.Outside.L_meta_144424_aux.witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp
