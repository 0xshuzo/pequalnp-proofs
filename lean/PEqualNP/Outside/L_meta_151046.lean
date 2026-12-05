import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_151046 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (262413911916543 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [1, 3]⟩, ⟨.or, [4, 0]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.and, [9, 5]⟩, ⟨.or, [10, 4]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
