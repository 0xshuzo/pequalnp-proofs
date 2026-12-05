import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143035 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (280439889657615 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.not, [2]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [4]⟩, ⟨.and, [8, 7]⟩], 9⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
