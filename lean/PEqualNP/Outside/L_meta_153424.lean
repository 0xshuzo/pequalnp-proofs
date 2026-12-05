import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153424 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17216886076900092586 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by

  refine ⟨⟨[⟨.not, [5]⟩, ⟨.and, [6, 4]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 0]⟩, ⟨.or, [10, 9]⟩], 11⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
