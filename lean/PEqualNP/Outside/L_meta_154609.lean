import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_154609 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229726866611961855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩,
             ⟨.and, [2, 6]⟩,
             ⟨.not, [4]⟩,
             ⟨.or, [1, 8]⟩,
             ⟨.or, [7, 9]⟩], 10⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with h | h | h | h | h <;> subst g <;> simp
  · decide
  · decide
