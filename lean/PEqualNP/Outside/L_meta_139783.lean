import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_139783 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069414649855 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.and, [2, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.not, [7]⟩, ⟨.or, [5, 8]⟩], 9⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
