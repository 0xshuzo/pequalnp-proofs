import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166291_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [9, 1]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 11]⟩, ⟨.or, [12, 3]⟩], 13⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18396922242610954062 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_166291_aux

theorem PEqualNP.Outside.L_meta_166291 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18396922242610954062 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_166291_aux.wit, PEqualNP.Outside.L_meta_166291_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_166291_aux.wit_val⟩
