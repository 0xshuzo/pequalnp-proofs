import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_153882 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12297904146400463872 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.not, [4]⟩, ⟨.and, [6, 1]⟩, ⟨.and, [3, 7]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [9, 0]⟩, ⟨.and, [9, 10]⟩, ⟨.or, [11, 8]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide
