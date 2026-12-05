import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167932_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 5]⟩, ⟨.and, [9, 3]⟩, ⟨.not, [7]⟩, ⟨.and, [11, 8]⟩, ⟨.or, [12, 10]⟩], 13⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18432388336791881864 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_167932_aux

theorem PEqualNP.Outside.L_meta_167932 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18432388336791881864 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) :=
  ⟨PEqualNP.Outside.L_meta_167932_aux.wit, PEqualNP.Outside.L_meta_167932_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_167932_aux.wit_val⟩
