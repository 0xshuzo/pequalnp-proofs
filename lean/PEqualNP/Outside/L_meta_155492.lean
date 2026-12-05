import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155492_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def wit : Circuit := ⟨[⟨.and, [1, 3]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [8, 7]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [11, 9]⟩], 12⟩

theorem wit_gates : FanInTwo wit := by
  intro g hg
  simp only [wit, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp, by simp⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem wit_val : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = (15948803192697227264 : ℕ).testBit (tableIndex x) := by
  decide +kernel

end PEqualNP.Outside.L_meta_155492_aux

theorem PEqualNP.Outside.L_meta_155492 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15948803192697227264 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) :=
  ⟨PEqualNP.Outside.L_meta_155492_aux.wit, PEqualNP.Outside.L_meta_155492_aux.wit_gates, by decide, PEqualNP.Outside.L_meta_155492_aux.wit_val⟩
