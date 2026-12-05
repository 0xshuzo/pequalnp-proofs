import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155389_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [0, 3]⟩, ⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 8]⟩], 11⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (13489181603900109619 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155389_aux

theorem PEqualNP.Outside.L_meta_155389 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13489181603900109619 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_155389_aux.wit, PEqualNP.Outside.L_meta_155389_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155389_aux.wit_val⟩
