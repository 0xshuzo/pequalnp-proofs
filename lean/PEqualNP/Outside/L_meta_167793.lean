import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167793 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12659530246663417518 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by

  refine ⟨⟨[⟨.not, [2]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [5, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.or, [8, 7]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [11, 0]⟩], 12⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
