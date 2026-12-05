import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166285_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.not, [5]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 2]⟩, ⟨.and, [4, 0]⟩, ⟨.and, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (6872493028504764415 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166285_aux

theorem PEqualNP.Outside.L_meta_166285 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6872493028504764415 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_166285_aux.wit, PEqualNP.Outside.L_meta_166285_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_166285_aux.wit_val⟩
