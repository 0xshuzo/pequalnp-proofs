import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_170672 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446465897267724288 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by

  refine ⟨⟨[⟨.or, [2, 1]⟩, ⟨.not, [6]⟩, ⟨.and, [7, 3]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [9, 5]⟩], 10⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
