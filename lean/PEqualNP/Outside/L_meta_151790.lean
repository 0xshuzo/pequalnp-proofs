import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151790_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [5, 0]⟩, ⟨.and, [5, 6]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [6]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [10, 3]⟩, ⟨.not, [11]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (23925738103767210 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_151790_aux

theorem PEqualNP.Outside.L_meta_151790 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (23925738103767210 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_151790_aux.wit, PEqualNP.Outside.L_meta_151790_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_151790_aux.wit_val⟩
