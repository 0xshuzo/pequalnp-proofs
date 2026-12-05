import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_171323 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148820867586457600 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 3]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [5, 8]⟩, ⟨.not, [0]⟩, ⟨.and, [10, 9]⟩, ⟨.and, [11, 4]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
