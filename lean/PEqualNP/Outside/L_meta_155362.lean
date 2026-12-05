import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155362_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [1, 0]⟩, ⟨.not, [5]⟩, ⟨.and, [7, 6]⟩, ⟨.or, [4, 8]⟩, ⟨.or, [9, 3]⟩], 10⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (18446742978492891118 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155362_aux

theorem PEqualNP.Outside.L_meta_155362 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742978492891118 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_155362_aux.wit, PEqualNP.Outside.L_meta_155362_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155362_aux.wit_val⟩
