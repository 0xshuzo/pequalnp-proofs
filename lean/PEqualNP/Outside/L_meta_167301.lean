import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_167301 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9259682304555483136 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [2, 1]⟩, ⟨.and, [6, 0]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [11, 5]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
