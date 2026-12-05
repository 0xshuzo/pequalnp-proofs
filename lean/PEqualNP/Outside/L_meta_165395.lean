import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165395 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4900197865260843008 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by

  refine ⟨⟨[⟨.and, [3, 1]⟩, ⟨.not, [6]⟩, ⟨.or, [7, 0]⟩, ⟨.not, [4]⟩, ⟨.not, [8]⟩, ⟨.or, [10, 9]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
