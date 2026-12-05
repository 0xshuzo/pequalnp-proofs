import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_156112 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1152651029041359360 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [3, 0]⟩, ⟨.and, [5, 2]⟩, ⟨.and, [7, 3]⟩, ⟨.not, [8]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
