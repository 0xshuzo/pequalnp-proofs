import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_152996 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11578931319744233472 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.not, [6]⟩, ⟨.or, [0, 7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [9, 5]⟩, ⟨.and, [10, 2]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
