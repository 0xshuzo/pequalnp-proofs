import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_166277 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3363009921807 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  refine ⟨⟨[⟨.or, [3, 4]⟩, ⟨.or, [6, 0]⟩, ⟨.and, [4, 7]⟩, ⟨.and, [5, 8]⟩, ⟨.and, [6, 1]⟩, ⟨.or, [9, 10]⟩, ⟨.or, [11, 2]⟩, ⟨.not, [12]⟩], 13⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
