import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167843 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18379039480549963527 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.and, [1, 4]⟩, ⟨.and, [1, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [8, 6]⟩, ⟨.not, [2]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [9, 3]⟩, ⟨.or, [11, 12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
