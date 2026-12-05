import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_143660 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6149102338930376703 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4) := by
  refine ⟨⟨[⟨.or, [5, 1]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [7, 0]⟩, ⟨.not, [8]⟩], 9⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
