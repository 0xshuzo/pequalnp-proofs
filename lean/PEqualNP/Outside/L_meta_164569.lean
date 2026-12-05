import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164569 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743322090274560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [4, 2]⟩, ⟨.and, [6, 0]⟩, ⟨.not, [7]⟩, ⟨.or, [4, 3]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [10, 5]⟩, ⟨.or, [11, 9]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
