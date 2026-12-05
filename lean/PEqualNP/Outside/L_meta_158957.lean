import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158957_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.and, [3, 6]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 4]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 7]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18374703036770553615 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158957_aux

theorem PEqualNP.Outside.L_meta_158957 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18374703036770553615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_158957_aux.wit, PEqualNP.Outside.L_meta_158957_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_158957_aux.wit_val⟩
