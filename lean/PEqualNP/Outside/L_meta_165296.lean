import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_165296 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14974412466061888716 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5) := by
  refine ⟨(⟨[⟨.or, [5, 3]⟩, ⟨.not, [2]⟩, ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 6]⟩, ⟨.or, [9, 1]⟩], 10⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
