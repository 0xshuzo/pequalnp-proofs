import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155973 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (278172146924799 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by

  refine ⟨⟨[⟨.not, [4]⟩, ⟨.not, [3]⟩, ⟨.or, [2, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [10, 6]⟩], 11⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
