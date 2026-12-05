import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139748 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18176805452107545664 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
