import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_152323_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [2, 3]⟩, ⟨.not, [0]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [8, 1]⟩, ⟨.not, [9]⟩, ⟨.not, [10]⟩], 11⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (14142644529479861316 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_152323_aux

theorem PEqualNP.Outside.L_meta_152323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14142644529479861316 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_152323_aux.wit, PEqualNP.Outside.L_meta_152323_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_152323_aux.wit_val⟩
