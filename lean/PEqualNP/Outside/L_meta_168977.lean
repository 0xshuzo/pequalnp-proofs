import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_168977 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1229782937960985395 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by

  refine ⟨⟨[⟨.and, [5, 0]⟩, ⟨.or, [6, 1]⟩, ⟨.not, [7]⟩, ⟨.not, [4]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [10, 8]⟩], 11⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
