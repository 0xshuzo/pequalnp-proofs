import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146365 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424317098 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.not, [3]⟩, ⟨.or, [6, 1]⟩, ⟨.and, [7, 4]⟩, ⟨.or, [0, 8]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [10, 5]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
