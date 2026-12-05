import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_146450 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148539392699138048 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 10]⟩
  ], 11⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide
  · decide +kernel
