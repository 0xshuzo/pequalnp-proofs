import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165452 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (361700868389994325 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.and, [5, 2]⟩, ⟨.or, [0, 6]⟩, ⟨.and, [3, 0]⟩, ⟨.not, [8]⟩, ⟨.or, [5, 9]⟩, ⟨.and, [10, 7]⟩, ⟨.not, [11]⟩], 12⟩, ?_, ?_, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
  · decide +kernel
