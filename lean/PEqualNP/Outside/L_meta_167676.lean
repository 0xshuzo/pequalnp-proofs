import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167676_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [4, 5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 1]⟩, ⟨.and, [2, 8]⟩, ⟨.not, [9]⟩, ⟨.or, [10, 6]⟩, ⟨.and, [11, 8]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18432388630850571276 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167676_aux

theorem PEqualNP.Outside.L_meta_167676 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388630850571276 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_167676_aux.wit, PEqualNP.Outside.L_meta_167676_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_167676_aux.wit_val⟩
