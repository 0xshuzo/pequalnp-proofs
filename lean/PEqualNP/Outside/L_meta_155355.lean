import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155355_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [5, 2]⟩, ⟨.not, [1]⟩, ⟨.or, [3, 6]⟩, ⟨.and, [2, 7]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 8]⟩, ⟨.not, [11]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (3476550485316415743 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155355_aux

theorem PEqualNP.Outside.L_meta_155355 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3476550485316415743 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_155355_aux.wit, PEqualNP.Outside.L_meta_155355_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155355_aux.wit_val⟩
