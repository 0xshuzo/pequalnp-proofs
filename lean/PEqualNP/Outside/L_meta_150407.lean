import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150407 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659375713740071715 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.not, [1]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [9, 8]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
