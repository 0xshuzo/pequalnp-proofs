import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_155945 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (154532923362508 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by

  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.and, [1, 8]⟩, ⟨.not, [4]⟩, ⟨.and, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
