import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170197_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [7, 0]⟩, ⟨.or, [8, 0]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [10, 5]⟩], 11⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18446744072535194112 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_170197_aux

theorem PEqualNP.Outside.L_meta_170197 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744072535194112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_170197_aux.wit, PEqualNP.Outside.L_meta_170197_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_170197_aux.wit_val⟩
