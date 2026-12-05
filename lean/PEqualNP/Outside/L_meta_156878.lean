import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156878 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14349485739791 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [2, 4]⟩, ⟨.or, [5, 4]⟩, ⟨.not, [1]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [10, 9]⟩, ⟨.or, [7, 11]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
