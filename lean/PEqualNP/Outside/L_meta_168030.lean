import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_168030_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.not, [3]⟩, ⟨.and, [6, 5]⟩, ⟨.or, [7, 2]⟩, ⟨.not, [0]⟩, ⟨.or, [8, 9]⟩], 10⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (17726157138045564405 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_168030_aux

theorem PEqualNP.Outside.L_meta_168030 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17726157138045564405 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) :=
  ⟨PEqualNP.Outside.L_meta_168030_aux.wit, PEqualNP.Outside.L_meta_168030_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_168030_aux.wit_val⟩
