import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_154091_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 3]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 1]⟩, ⟨.not, [9]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 12]⟩], 13⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18446687778147109068 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_154091_aux

theorem PEqualNP.Outside.L_meta_154091 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446687778147109068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_154091_aux.wit, PEqualNP.Outside.L_meta_154091_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_154091_aux.wit_val⟩
