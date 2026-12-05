import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158002_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [2, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 1]⟩], 11⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (14771751801334844620 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_158002_aux

theorem PEqualNP.Outside.L_meta_158002 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771751801334844620 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) :=
  ⟨PEqualNP.Outside.L_meta_158002_aux.wit, PEqualNP.Outside.L_meta_158002_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_158002_aux.wit_val⟩
