import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158889 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18085043209484957936 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨(⟨[⟨.and, [1, 3]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩,
    ⟨.or, [2, 8]⟩], 9⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
