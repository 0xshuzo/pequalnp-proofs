import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_160187 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18441958917497749452 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [1, 3]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [5, 7]⟩, ⟨.or, [6, 8]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [9, 10]⟩], 12⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
