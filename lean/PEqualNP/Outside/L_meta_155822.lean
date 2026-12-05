import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155822_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [4, 1]⟩, ⟨.or, [1, 6]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 2]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [10]⟩, ⟨.or, [11, 12]⟩], 13⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (12297830483668963087 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155822_aux

theorem PEqualNP.Outside.L_meta_155822 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297830483668963087 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_155822_aux.wit, PEqualNP.Outside.L_meta_155822_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155822_aux.wit_val⟩
