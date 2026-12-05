import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_164895 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13527330772729117610 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨(⟨[⟨.and, [2, 4]⟩, ⟨.or, [3, 6]⟩, ⟨.not, [1]⟩, ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩ : PEqualNP.CircuitLowerBounds.Circuit), ?_, by decide, ?_⟩
  · intro g hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
