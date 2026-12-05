import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152577 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18302063727949183224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [7, 8]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
