import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_150511 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (844490213687295 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [2, 3]⟩, ⟨.and, [4, 1]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [8, 7]⟩, ⟨.or, [9, 8]⟩, ⟨.not, [10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
