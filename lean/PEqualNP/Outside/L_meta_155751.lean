import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155751_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [0, 3]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 7]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [11, 7]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (6124988953121543168 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155751_aux

theorem PEqualNP.Outside.L_meta_155751 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6124988953121543168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_155751_aux.wit, PEqualNP.Outside.L_meta_155751_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155751_aux.wit_val⟩
