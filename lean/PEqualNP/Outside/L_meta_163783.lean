import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_163783 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (538981171 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by

  refine ⟨⟨[⟨.and, [0, 2]⟩, ⟨.not, [4]⟩, ⟨.or, [6, 7]⟩, ⟨.not, [8]⟩, ⟨.or, [9, 1]⟩, ⟨.or, [5, 10]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  ·
    intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ⟨by decide, by decide⟩
      | simp
  · decide
  · decide
