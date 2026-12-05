import Mathlib
import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

theorem PEqualNP.Outside.L_meta_158383 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14757395258967116996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨⟨[⟨.or, [3, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.not, [0]⟩, ⟨.and, [1, 8]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [1, 6]⟩, ⟨.or, [10, 11]⟩], 12⟩, ?_, by decide, by decide⟩
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
