import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152418 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3459045985307656191 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by

  refine ⟨⟨[⟨.and, [3, 2]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [9, 7]⟩, ⟨.and, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
